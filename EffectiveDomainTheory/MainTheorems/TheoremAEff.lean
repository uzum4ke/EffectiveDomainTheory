import EffectiveDomainTheory.MainTheorems.TheoremA
import EffectiveDomainTheory.DomainTheory.PosetCompletion
import EffectiveDomainTheory.DomainTheory.PosetLifting
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Theorem A in `Eff`

The manuscript, *Synthetic Computability via Effective Domain Theory*, states Theorem A (admitted
completion and execution) in the effective topos, in four parts. `TheoremAEff` has one field for
each part, and each part is a structure with one field for each clause. The clause is quoted in the
docstring of its field.

| Part | Structure | Source |
| --- | --- | --- |
| (1) Completion and maximality | `TheoremA.Completion` | Theorem 10.3, Proposition 10.5 |
| (2) Structure of the algebras | `TheoremA.Algebras` | Theorem 12.2, Proposition 11.2 |
| (3) Lifting partiality | `TheoremA.Partiality` | Theorem 23.1, Corollary 23.2 |
| (4) Iteration and finite return | `TheoremA.Iteration` | Theorems 34.11, 34.13 and 34.24 |

`Eff` is `RT(K₁, K₁)`: upstream's `NativeExactCompletion` is by definition the category of
realizability objects over its machine algebra `K₁` (`RelativeNative`). Its `Σ` is the relative
`Σ` of `RT(K₁, K₁)`, and this is upstream's semidecidable truth (the field `sigma_eq`, from
`NativeComparison.sigmaTruth_native`). The dominance is `Relative.rosoliniDominance`
(Theorem 4.15), and `L` is any classifier of `Σ`-partial maps of `Eff`, for instance the
constructed `PartialSingleton.classifier`.

`J` is the monad of admitted ideals on the category `Pos(Eff)` of internal posets
(`IdealSubmonad.posMonad`). A `J`-algebra is an internal poset with a structure map. The library
builds the monad on internal preorders as well, with the same algebras (Lemma 10.4, the field
`Algebras.posets`).

`theoremA_eff` proves the theorem from `theoremA`, `theoremA_recursion` and `PosetCompletion`.
-/

noncomputable section

universe v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic
open IdealSubmonad (Pos)
open Partial (algebraMonad)
open FiniteReturns AlgebraIteration AlgebraTrace

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => Relative.sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => Relative.rosoliniDominance.{0, v} (p := K₁)
set_option hygiene false in
local notation "hbₑ" => Relative.bot_mem_sigma.{0, v} (p := K₁)
set_option hygiene false in
local notation "hNₑ" => Relative.modelNumerals_overt.{0, v} (p := K₁)
set_option hygiene false in
local notation "𝒩ₑ" => Relative.modelNumerals.{0, v} K₁
set_option hygiene false in
local notation "Jₑ" => IdealSubmonad.posMonad (Admitted.submonad ρₑ σₑ)
set_option hygiene false in
local notation "AΣ" => IdealSubmonad.Algebra (Admitted.submonad ρₑ σₑ)

namespace TheoremA

/-- **Theorem A(1), completion and maximality, in `Eff`.** -/
structure Completion : Prop where
  /-- "The admitted ideals": an ideal is admitted exactly when its pairing with every semidecidable
  upper predicate lies in `Σ`, in every context. -/
  admitted : ∀ (P : Pos ρₑ) {Γ : Effₑ} (I : Γ ⟶ (Ideal.obj P.obj).carrier),
    ((Admitted.submonad ρₑ σₑ).onPosets.locus P).Factors I ↔
      ∀ ⦃T : Effₑ⦄ (e : T ⟶ Γ) (u : T ⟶ (SemidecidableUpper.obj σₑ P.obj).carrier),
        (σₑ).Factors (lift u (e ≫ I) ≫ SemidecidableUpper.pairing σₑ P.obj)
  /-- "The admitted ideals form a … monad `J` on the internal posets of `Eff`": `J P` is the poset
  of admitted ideals, ordered by inclusion. The unit sends `p` to `↓p`, and `J f` and the
  multiplication are the lower image and the union of ideals. -/
  monad : ∀ P : Pos ρₑ,
    ((Jₑ).obj P).obj =
      (Ideal.obj P.obj).induced ((Admitted.submonad ρₑ σₑ).onPosets.locus P).arrow ∧
    ((Jₑ).η.app P).hom ≫ (Admitted.submonad ρₑ σₑ).incl P.obj = Ideal.yoneda P.obj ∧
    (∀ {Q : Pos ρₑ} (f : P ⟶ Q), ((Jₑ).map f).hom ≫ (Admitted.submonad ρₑ σₑ).incl Q.obj =
      (Admitted.submonad ρₑ σₑ).incl P.obj ≫ Ideal.completionFunctor.map f.hom) ∧
    ((Jₑ).μ.app P).hom ≫ (Admitted.submonad ρₑ σₑ).incl P.obj =
      (Admitted.submonad ρₑ σₑ).incl ((Jₑ).obj P).obj ≫
        Ideal.completionFunctor.map ((Admitted.submonad ρₑ σₑ).incl P.obj) ≫ Ideal.flatten P.obj
  /-- "… a locally monotone KZ monad". -/
  locally_monotone : ∀ {P Q : Pos ρₑ} {f g : P ⟶ Q}, f ≤ g → (Jₑ).map f ≤ (Jₑ).map g
  /-- "Its unit `η` satisfies the KZ inequality `J η_P ≤ η_{J P}` for each internal poset `P`." -/
  kz : ∀ P : Pos ρₑ, (Jₑ).map ((Jₑ).η.app P) ≤ (Jₑ).η.app ((Jₑ).obj P)
  /-- "The monad `J` is … [an] internal submonad of ideal completion for which `Σ` has the
  corresponding suprema, computed in `Ω`." -/
  sigma_suprema : (Admitted.submonad ρₑ σₑ).onPosets.AdmitsSigmaSups σₑ
  /-- "The monad `J` is the largest" such submonad: it contains every other one. -/
  largest : ∀ D : PosSubmonad ρₑ, D.AdmitsSigmaSups σₑ →
    ∀ P : Pos ρₑ, D.locus P ≤ (Admitted.submonad ρₑ σₑ).onPosets.locus P

/-- **Theorem A(2), structure of the algebras, in `Eff`.** -/
structure Algebras : Prop where
  /-- "`J`-algebras" are internal posets with a structure map: every algebra is separated, and the
  algebras of `J` on posets and on preorders are the same (Lemma 10.4). -/
  posets : (∀ X : AΣ, X.A.IsSeparated) ∧ Nonempty ((Jₑ).Algebra ≌ AΣ)
  /-- "The category of `J`-algebras is cartesian closed." -/
  cartesian_closed : HasFiniteProducts AΣ ∧
    Nonempty (@MonoidalClosed AΣ _ (Admitted.algebraCartesian ρₑ σₑ).toMonoidalCategory)
  /-- "A `J`-algebra is a retract of a free one precisely when its structure map has a left
  adjoint." -/
  retract_iff_adjoint : ∀ X : AΣ,
    (∃ (B : Pos ρₑ) (s : X ⟶ (Admitted.monad ρₑ σₑ).free.obj B.obj)
        (q : (Admitted.monad ρₑ σₑ).free.obj B.obj ⟶ X), s ≫ q = 𝟙 X) ↔
      ∃ t : X.A ⟶ (Admitted.submonad ρₑ σₑ).obj X.A, OmegaFunctor.IsAdjoint t X.a

variable (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y)

/-- **Theorem A(3), lifting partiality, in `Eff`.** -/
structure Partiality : Prop where
  /-- "The monad that classifies partial maps with semidecidable domain": a partial map
  `X ↩ U → Y` with `U` semidecidable is the pullback of `Y ↣ L Y` along exactly one map
  `X → L Y`, and every pullback of `Y ↣ L Y` has a semidecidable domain. -/
  classifies : ∀ {X Y : Effₑ},
    (∀ {U : Effₑ} (m : U ⟶ X) [Mono m] (v : U ⟶ Y), Admissible ρₑ σₑ (Subobject.mk m) →
      ∃! f : X ⟶ (L Y).obj, IsPullback v m (L Y).defined f) ∧
    ∀ f : X ⟶ (L Y).obj,
      Admissible ρₑ σₑ ((Subobject.pullback f).obj (Subobject.mk (L Y).defined))
  /-- "The monad … lifts to `J`-algebras along a distributive law": there is a law `J L ⇒ L J`, and
  the monad `algebraMonad` it induces on algebras lies over `L`, with the same unit and
  multiplication. -/
  distributive : ∃ l : MonadDistributiveLaw (Admitted.monad ρₑ σₑ) (Partial.monad hDₑ L),
    algebraMonad hDₑ L = l.liftedMonad ∧
    (algebraMonad hDₑ L).toFunctor ⋙ Monad.forget (Admitted.monad ρₑ σₑ) =
      Monad.forget (Admitted.monad ρₑ σₑ) ⋙ (Partial.monad hDₑ L).toFunctor ∧
    ∀ X : AΣ, ((algebraMonad hDₑ L).obj X).a = l.app.app X.A ≫ (Partial.monad hDₑ L).map X.a ∧
      ((algebraMonad hDₑ L).η.app X).f = (Partial.monad hDₑ L).η.app X.A ∧
      ((algebraMonad hDₑ L).μ.app X).f = (Partial.monad hDₑ L).μ.app X.A
  /-- The law is between the monads `J` and `L` on the category `Pos(Eff)` of internal posets: it
  has the components of the law above. -/
  distributive_posets :
    ∃ l : MonadDistributiveLaw (Admitted.submonad ρₑ σₑ).posMonad (Partial.posMonad hDₑ L),
      ∀ P : IdealSubmonad.Pos ρₑ, (l.app.app P).hom = (Partial.distributiveLaw hDₑ L).app.app P.obj

/-- **Theorem A(4), iteration and finite return, in `Eff`.** For a loop `f : X → L(Y + X)` of
algebras, `equationArrow f` is its underlying partial map, and `ReturnsIn L 𝒩 f n x y` says that
the run of `f` from `x` returns `y` after exactly `n` updates of the state. -/
structure Iteration [HasFiniteCoproducts AΣ] : Prop where
  /-- "The lifted monad is a complete Elgot monad." -/
  elgot : ∃ E : CompleteElgotMonad (algebraMonad hDₑ L),
    ∀ {X Y : AΣ} (f : X ⟶ (algebraMonad hDₑ L).obj (Y ⨿ X)), E.iterate f = iterateHom hDₑ hbₑ hNₑ f
  /-- "Its iteration returns the value of the first run that exits after finitely many steps": the
  iteration of `f` has the value `y` at `x` exactly when a run from `x` returns `y` after some
  number `n` of updates. -/
  value : ∀ {X Y : AΣ} (f : X ⟶ (algebraMonad hDₑ L).obj (Y ⨿ X)) {T : Effₑ}
    (x : T ⟶ X.A.carrier) (y : T ⟶ Y.A.carrier),
    x ≫ (iterateHom hDₑ hbₑ hNₑ f).f.arrow = y ≫ (L _).defined ↔
      ∃ n : T ⟶ (𝒩ₑ).N, ReturnsIn L 𝒩ₑ (equationArrow hDₑ hbₑ f) n x y
  /-- "… the first run that exits": a run that returns at once has made no update. Any other run
  updates the state and returns from there. The number of updates and the value are unique. -/
  first_return : ∀ {X Y : Effₑ} (f : X ⟶ (L (Y ⨿ X)).obj) {T : Effₑ} (x : T ⟶ X),
    (∀ y : T ⟶ Y, ReturnsIn L 𝒩ₑ f ((𝒩ₑ).zeroAt T) x y ↔
      x ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ X)).defined) ∧
    (∀ (n : T ⟶ (𝒩ₑ).N) (y : T ⟶ Y), ReturnsIn L 𝒩ₑ f (n ≫ (𝒩ₑ).succ) x y ↔
      ∃ x' : T ⟶ X, x ≫ f = (x' ≫ coprod.inr) ≫ (L (Y ⨿ X)).defined ∧
        ReturnsIn L 𝒩ₑ f n x' y) ∧
    ∀ {n n' : T ⟶ (𝒩ₑ).N} {y y' : T ⟶ Y}, ReturnsIn L 𝒩ₑ f n x y → ReturnsIn L 𝒩ₑ f n' x y' →
      n = n' ∧ y = y'
  /-- "Its iteration … induces a trace for coproducts on the Kleisli category":
  `Tr(h) = [η, (h ι_U)‡]⋆ h ι_X`. -/
  trace : letI := (kleisliCoproducts (algebraMonad hDₑ L)).monoidal
    letI := (kleisliCoproducts (algebraMonad hDₑ L)).symmetric
    ∃ Tr : SymmetricTrace (Kleisli (algebraMonad hDₑ L)),
      ∀ {X Y U : AΣ} (h : X ⨿ U ⟶ (algebraMonad hDₑ L).obj (Y ⨿ U)),
        (Tr.trace (X := .mk _ X) (Y := .mk _ Y) (.mk _ U) (.mk h)).of =
          coprod.inl ≫ h ≫ kleisliExt (algebraMonad hDₑ L)
            (coprod.desc ((algebraMonad hDₑ L).η.app Y) (iterateHom hDₑ hbₑ hNₑ (coprod.inr ≫ h)))
  /-- "Its iteration … agrees with the stagewise description of the same runs equipped with their
  return tags and outputs." The running object `Run(f)` shows at each stage whether the run has
  returned and, if so, after how many updates and with which output. Its return tags mark the runs,
  and the result read from them is the iteration of `f`. -/
  stagewise : ∀ {X Y : AΣ} (f : X ⟶ (algebraMonad hDₑ L).obj (Y ⨿ X)),
    ∃ m : InverseDiagram.IsMarked σₑ (Run L 𝒩ₑ (equationArrow hDₑ hbₑ f))
        (returnObservation L 𝒩ₑ (equationArrow hDₑ hbₑ f)),
      InverseDiagram.res L hNₑ m = (iterateHom hDₑ hbₑ hNₑ f).f.arrow
  /-- The runs in `stagewise` are the runs in `value`: an element of `Run(f)` over `x` carries the
  tag `(n, y)` at stage `n + 1` exactly when the run from `x` returns `y` after `n` updates. -/
  same_runs : ∀ {X Y : Effₑ} (f : X ⟶ (L (Y ⨿ X)).obj) {T : Effₑ} (n : T ⟶ (𝒩ₑ).N) (x : T ⟶ X)
    (y : T ⟶ Y), ReturnsIn L 𝒩ₑ f n x y ↔
      ∃ g : T ⟶ (Run L 𝒩ₑ f).total, g ≫ (Run L 𝒩ₑ f).stage = n ≫ (𝒩ₑ).succ ∧
        g ≫ (Run L 𝒩ₑ f).base = x ∧
        InverseDiagram.HasTag (g ≫ (returnObservation L 𝒩ₑ f).arrow) n y
  /-- The stagewise description of the trace: the guarded process which enters the loop `h ι_U` from
  `h ι_X` is marked by its return tags, and the result read from them is the trace of `h`. -/
  stagewise_trace : ∀ {X Y U : AΣ} (h : X ⨿ U ⟶ (algebraMonad hDₑ L).obj (Y ⨿ U)),
    ∃ m : InverseDiagram.IsMarked σₑ (guardedExec 𝒩ₑ hDₑ hbₑ (carrierMap hDₑ hbₑ h))
        (execObservation 𝒩ₑ hDₑ hbₑ (carrierMap hDₑ hbₑ h)),
      InverseDiagram.res L hNₑ m = (traceHom hDₑ hbₑ hNₑ h).f.arrow

end TheoremA

/-- **Theorem A (admitted completion and execution) in `Eff`**, one field for each part of the
manuscript's statement. `L` classifies the `Σ`-partial maps of `Eff`. -/
structure TheoremAEff (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y) :
    Prop where
  /-- The `Σ` of `RT(K₁, K₁)` is the `Σ` of `Eff`, the semidecidable truth values. -/
  sigma_eq : σₑ = semidecidableTruth.{v}
  /-- **(1) Completion and maximality.** -/
  completion : TheoremA.Completion.{v}
  /-- **(2) Structure of the algebras.** -/
  algebras : TheoremA.Algebras.{v}
  /-- **(3) Lifting partiality.** -/
  partiality : TheoremA.Partiality L
  /-- **(4) Iteration and finite return.** -/
  iteration : haveI := Admitted.algebra_hasFiniteCoproducts hbₑ
    TheoremA.Iteration L

namespace TheoremA

theorem completion_eff : Completion.{v} where
  admitted P _ I := Admitted.factors_iff σₑ P.obj I
  monad P := ⟨rfl, (Admitted.submonad ρₑ σₑ).unit_incl P.obj,
    fun f => (Admitted.submonad ρₑ σₑ).map_incl f.hom, (Admitted.submonad ρₑ σₑ).mult_incl P.obj⟩
  locally_monotone h := (Admitted.submonad ρₑ σₑ).posMonad_map_monotone h
  kz P := (Admitted.submonad ρₑ σₑ).posMonad_kockZoeberlein P
  sigma_suprema := PosSubmonad.admitted_admitsSigmaSups σₑ
  largest _ h := PosSubmonad.admitsSigmaSups_iff.mp h

theorem algebras_eff : Algebras.{v} where
  posets := ⟨fun X => (Admitted.submonad ρₑ σₑ).algebra_separated X,
    ⟨(Admitted.submonad ρₑ σₑ).posAlgebraEquiv⟩⟩
  cartesian_closed := ⟨by let _ := Admitted.algebraCartesian ρₑ σₑ; infer_instance,
    ⟨Admitted.algebraMonoidalClosed ρₑ σₑ⟩⟩
  retract_iff_adjoint X := (Admitted.submonad ρₑ σₑ).free_retract_iff_adjoint X

variable (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y)

theorem partiality_eff : Partiality L where
  classifies {_ Y} := ⟨fun m _ v h => (L Y).universal m v h,
    fun f => admissible_pullback ρₑ σₑ f (L Y).admissible⟩
  distributive := ⟨Partial.distributiveLaw hDₑ L, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  distributive_posets := ⟨Partial.posDistributiveLaw hDₑ L, fun _ => rfl⟩

theorem iteration_eff [HasFiniteCoproducts AΣ] : Iteration L where
  elgot := ⟨AlgebraIteration.completeElgot L hDₑ hbₑ hNₑ, fun _ => rfl⟩
  value f _ x y := by
    rw [iterateHom_arrow]
    exact iterate_value hDₑ hbₑ hNₑ _ x y
  first_return f _ x := ⟨fun y => returnsIn_zero x y, fun n y => returnsIn_succ n x y,
    fun h h' => by
      obtain rfl := returnsIn_length_unique h h'
      exact ⟨rfl, returnsIn_output_unique h h'⟩⟩
  trace := ⟨executionTrace L hDₑ hbₑ hNₑ, fun h => executionTrace_of hDₑ hbₑ hNₑ h⟩
  stagewise f := ⟨run_isMarked 𝒩ₑ hDₑ hbₑ _,
    (res_run 𝒩ₑ hDₑ hbₑ hNₑ _).trans (iterateHom_arrow hDₑ hbₑ hNₑ f).symm⟩
  same_runs f _ n x y := by
    refine Iff.trans ?_ ((runFamily_marks 𝒩ₑ hDₑ hbₑ f).exists_iff n x y)
    constructor
    · exact fun h => ⟨mkReturn h, mkReturn_length h, mkReturn_source h, mkReturn_output h⟩
    · rintro ⟨w, rfl, rfl, rfl⟩
      exact (returnsIn_self L 𝒩ₑ f).comp w
  stagewise_trace h := ⟨exec_isMarked hDₑ hbₑ _,
    (res_exec hDₑ hbₑ hNₑ _).trans (traceHom_arrow hDₑ hbₑ hNₑ h).symm⟩

end TheoremA

/-- **Theorem A in `Eff`.** -/
theorem theoremA_eff (L : ∀ Y : RealizabilityObject.{0, v} K₁, PartialMapClassifier ρₑ σₑ Y) :
    TheoremAEff L where
  sigma_eq := NativeComparison.sigmaTruth_native
  completion := TheoremA.completion_eff
  algebras := TheoremA.algebras_eff
  partiality := TheoremA.partiality_eff L
  iteration :=
    haveI := Admitted.algebra_hasFiniteCoproducts hbₑ
    TheoremA.iteration_eff L

end EffectiveDomainTheory
