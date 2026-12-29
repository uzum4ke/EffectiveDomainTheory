import EffectiveDomainTheory.PartialFunctions.Guarded.CountedAlgebras
import EffectiveDomainTheory.Programs.CoveredReturns
import EffectiveDomainTheory.Programs.PresentedIteration

/-!
# Codes for the return tag (§39, "Preserving the return tag")

The transition `h_count` returns the position `ℓ_h` together with the value of the trace.

**Projective covers.** `h ↦ Tr(h_count)` is a morphism of function algebras, so the two coordinates
are implemented together, by Theorem 39.2 at the interface `N × U` and the output `N × Y`.

* `AlgebraIteration.exists_countCode`: the total map of names over `h ↦ Tr(h_count)`.
  `AlgebraIteration.denotes_countCode` obtains it from the code of the feedback and a code of
  `h ↦ h_count`.
* `AlgebraIteration.countCode_returns`: the code returns `(n, y)` at `x` exactly when the named
  transition leads from `x` to `y` by its path with `n` continuations.
  `AlgebraIteration.countCode_extent`: its domain is the domain of the trace.
* `AlgebraIteration.countCode_forget`: the projection of the code is a code for the second square of
  Theorem 39.2, and `AlgebraIteration.countCode_agrees`: it has the denotation of every such code.
* `AlgebraIteration.exists_iterCountCode`, `iterCountCode_returns`, `iterCountCode_forget`,
  `iterCountCode_agrees`: the same for iteration, by `h = [f, f]`.

**Arbitrary covers.** The names of `N × X` are the pairs of a number and a name of `X`
(`countPres`).

* `PartialSpan.represents_count`: a span which represents `h` gives a span which represents
  `h_count`, by attaching the position to each return and to each continuation. So the lists of
  Proposition 38.6 for this span carry the positions (`PartialSpan.countedTrace`), and they denote
  the counted trace (`PartialSpan.denote_countedTrace`).
* `PartialSpan.countedTrace_agree`: after the projection to `Y` they are in the class of the
  feedback span of `h`.
* `PartialSpan.countedIterate`, `denote_countedIterate`, `countedIterate_agree`: the same for
  iteration, by `h = [f, f]` (`PartialSpan.represents_copair`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums FiniteReturns
open PartialMapClassifier (liftingFunctor)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C]

/-! ## Codes on projective covers -/

namespace AlgebraIteration

open Admitted IdealSubmonad AlgebraLift AlgebraRecursion AlgebraTrace DiscreteFeedback
open Partial (algebraMonad)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable [HasFiniteCoproducts (submonad ρ σ).Algebra]
variable {X Y U : (submonad ρ σ).Algebra} {T N N' D D' : C}

variable (L X Y U) in
/-- `h ↦ Tr(h_count)`, a morphism `[X + U, LΣ(Y + U)]Σ → [X, LΣ(N × Y)]Σ` of algebras. -/
abbrev countedTraceMorphism :
    entries L hD (X ⨿ U) Y U ⟶ solutions L hD X (withCount 𝒩 Y) :=
  countMorphism L hD X Y U 𝒩 ≫ traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)

section Feedback

variable (q : N ⟶ (entries L hD (X ⨿ U) Y U).A.carrier)
  (r : D ⟶ (solutions L hD X (withCount 𝒩 Y)).A.carrier)

omit [HasFiniteCoproducts C] in
/-- **§39.** A projective presentation of the entering equations has a total map of names over
`h ↦ Tr(h_count)`, which implements the count and the value together. -/
theorem exists_countCode [IsRegularEpi r] (h : RegularProjective N) :
    ∃ countCode : N ⟶ D, Denotes q r countCode (countedTraceMorphism L hD hb hN X Y U).f.arrow :=
  exists_denotes q r h _

variable {q r} {c : N ⟶ D}

omit [HasFiniteCoproducts C] in
/-- The code is a code of `h ↦ h_count` followed by the code of Theorem 39.2 for the feedback on the
interface `N × U`. -/
theorem denotes_countCode {q' : N' ⟶ (entries L hD (X ⨿ withCount 𝒩 U) (withCount 𝒩 Y)
    (withCount 𝒩 U)).A.carrier} {e : N ⟶ N'} {c' : N' ⟶ D}
    (he : Denotes q q' e (countMorphism L hD X Y U 𝒩).f.arrow)
    (hc : Denotes q' r c'
      (traceMorphism L hD hb hN X (withCount 𝒩 Y) (withCount 𝒩 U)).f.arrow) :
    Denotes q r (e ≫ c') (countedTraceMorphism L hD hb hN X Y U).f.arrow :=
  he.comp hc

/-- **Evaluation**: the code names the counted trace of the named transition. -/
theorem countCode_value (h : Denotes q r c (countedTraceMorphism L hD hb hN X Y U).f.arrow)
    (n : T ⟶ N) (x : T ⟶ X.A.carrier) : solValue hD ((n ≫ c) ≫ r) x =
      lift (n ≫ q) x ≫ countedTrace 𝒩 hD hb hN
        (feedbackParametrized hD (entryFamily L hD hb X Y U)) := by
  rw [← value_countMorphism hD hb hN, Category.assoc, show c ≫ r = q ≫ _ from h, Category.assoc]

/-- **The two coordinates**: the code returns `(k, y)` at `x` exactly when the path of the named
transition with `k` continuations leads from `x` to `y`. -/
theorem countCode_returns (h : Denotes q r c (countedTraceMorphism L hD hb hN X Y U).f.arrow)
    (n : T ⟶ N) (x : T ⟶ X.A.carrier) (k : T ⟶ 𝒩.N) (y : T ⟶ Y.A.carrier) :
    solValue hD ((n ≫ c) ≫ r) x = lift k y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined ↔
      ∃ l : T ⟶ ListObject.obj ρ 𝒩 ((entries L hD (X ⨿ U) Y U).A.carrier ⊗ U.A.carrier),
        TraceHistory.Valid (feedbackParametrized hD (entryFamily L hD hb X Y U))
          (lift (n ≫ q) x ≫ coprod.inl) l y ∧ l ≫ ListObject.length = k := by
  rw [← TraceHistory.pathMap_value hD hb, ← countedTrace_value hD hb hN]
  exact iff_of_eq (congrArg (· = lift k y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined)
    (countCode_value hD hb hN h n x))

variable {r₀ : D' ⟶ (solutions L hD X Y).A.carrier} {p : D ⟶ D'}

/-- **Projection recovers the second square of Theorem 39.2**: after a code of the projection
`LΣ(π₂)`, the code of the counted trace is a code of the trace. -/
theorem countCode_forget (h : Denotes q r c (countedTraceMorphism L hD hb hN X Y U).f.arrow)
    (hp : Denotes r r₀ p (postcompose X ((algebraMonad hD L).map
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y))).f.arrow) :
    Denotes q r₀ (c ≫ p) (traceMorphism L hD hb hN X Y U).f.arrow := by
  have e := congrArg (fun g => g.f.arrow) (countMorphism_forget (L := L) (𝒩 := 𝒩) hD hb hN
    (X := X) (Y := Y) (U := U))
  exact (show (c ≫ p) ≫ r₀ = _ from h.comp hp).trans (congrArg (q ≫ ·) e)

/-- The projection has the denotation of every code of the feedback. -/
theorem countCode_agrees (h : Denotes q r c (countedTraceMorphism L hD hb hN X Y U).f.arrow)
    (hp : Denotes r r₀ p (postcompose X ((algebraMonad hD L).map
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y))).f.arrow) {c₀ : N ⟶ D'}
    (h₀ : Denotes q r₀ c₀ (traceMorphism L hD hb hN X Y U).f.arrow) :
    (c ≫ p) ≫ r₀ = c₀ ≫ r₀ :=
  (show _ = _ from countCode_forget hD hb hN h hp).trans (show _ = _ from h₀).symm

/-- The code is defined exactly where the trace of the named transition is. -/
theorem countCode_extent (h : Denotes q r c (countedTraceMorphism L hD hb hN X Y U).f.arrow)
    (n : T ⟶ N) (x : T ⟶ X.A.carrier) : Partial.extent (solValue hD ((n ≫ c) ≫ r) x) =
      Partial.extent (solValue hD ((n ≫ q) ≫ (traceMorphism L hD hb hN X Y U).f.arrow) x) := by
  have e : Partial.extent (lift (n ≫ q) x ≫ countedTrace 𝒩 hD hb hN
      (feedbackParametrized hD (entryFamily L hD hb X Y U))) =
        Partial.extent (lift (n ≫ q) x ≫
          traceFamily 𝒩 hD hb (entryFamily L hD hb X Y U) hN) := by
    rw [Partial.extent_substitute, ← countTransition_trace, countTransition_extent,
      Partial.extent_substitute, traceFamily]
  exact (congrArg Partial.extent (countCode_value hD hb hN h n x)).trans
    (e.trans (congrArg Partial.extent (value_traceFamily hD hb hN (n ≫ q) x).symm))

end Feedback

section Iteration

variable (L X Y) in
/-- `f ↦ Tr([f, f]_count)`, a morphism `[X, LΣ(Y + X)]Σ → [X, LΣ(N × Y)]Σ` of algebras. -/
abbrev countedIterationMorphism : equations L hD X Y ⟶ solutions L hD X (withCount 𝒩 Y) :=
  copairMorphism L hD X Y ≫ countedTraceMorphism L hD hb hN X Y X

variable (q : N ⟶ (equations L hD X Y).A.carrier)
  (r : D ⟶ (solutions L hD X (withCount 𝒩 Y)).A.carrier)

omit [HasFiniteCoproducts C] in
/-- **§39, for iteration.** A projective presentation of the equations has a total map of names over
`f ↦ Tr([f, f]_count)`, which implements the number of updates and the value together. -/
theorem exists_iterCountCode [IsRegularEpi r] (h : RegularProjective N) :
    ∃ code : N ⟶ D, Denotes q r code (countedIterationMorphism L hD hb hN X Y).f.arrow :=
  exists_denotes q r h _

variable {q r} {c : N ⟶ D}

/-- **The two coordinates**: the code returns `(k, y)` at `x` exactly when the named equation
returns `y` from `x` after `k` updates. -/
theorem iterCountCode_returns
    (h : Denotes q r c (countedIterationMorphism L hD hb hN X Y).f.arrow) (n : T ⟶ N)
    (x : T ⟶ X.A.carrier) (k : T ⟶ 𝒩.N) (y : T ⟶ Y.A.carrier) :
    solValue hD ((n ≫ c) ≫ r) x = lift k y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined ↔
      ReturnsIn L 𝒩 (parametrized hD (family L hD X Y hb)) k (lift (n ≫ q) x) y := by
  have e : (n ≫ c) ≫ r = (n ≫ q) ≫ (countedIterationMorphism L hD hb hN X Y).f.arrow := by
    rw [Category.assoc, show c ≫ r = q ≫ _ from h, Category.assoc]
  exact (iff_of_eq (congrArg (fun t => solValue hD t x =
    lift k y ≫ (L (𝒩.N ⊗ Y.A.carrier)).defined) e)).trans
      (copair_count_value hD hb hN (n ≫ q) x k y)

variable {r₀ : D' ⟶ (solutions L hD X Y).A.carrier} {p : D ⟶ D'}

/-- **Projection recovers the first square of Theorem 39.2.** -/
theorem iterCountCode_forget
    (h : Denotes q r c (countedIterationMorphism L hD hb hN X Y).f.arrow)
    (hp : Denotes r r₀ p (postcompose X ((algebraMonad hD L).map
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y))).f.arrow) :
    Denotes q r₀ (c ≫ p) (iterationMap L hD X Y hb hN).f.arrow := by
  have e := congrArg (fun g => g.f.arrow) ((Category.assoc _ _ _).trans
    (copair_count_forget (L := L) (𝒩 := 𝒩) hD hb hN (X := X) (Y := Y)))
  exact (show (c ≫ p) ≫ r₀ = _ from h.comp hp).trans (congrArg (q ≫ ·) e)

/-- The projection has the denotation of every code of the iteration. -/
theorem iterCountCode_agrees
    (h : Denotes q r c (countedIterationMorphism L hD hb hN X Y).f.arrow)
    (hp : Denotes r r₀ p (postcompose X ((algebraMonad hD L).map
      ((submonad ρ σ).productSecond (disc ρ σ 𝒩.N) Y))).f.arrow) {c₀ : N ⟶ D'}
    (h₀ : Denotes q r₀ c₀ (iterationMap L hD X Y hb hN).f.arrow) :
    (c ≫ p) ≫ r₀ = c₀ ≫ r₀ :=
  (show _ = _ from iterCountCode_forget hD hb hN h hp).trans (show _ = _ from h₀).symm

end Iteration

end AlgebraIteration

/-! ## Covered spans on arbitrary covers -/

variable (ρ) in
/-- The names `N × C_X` of `N × X`: a number and a name. -/
def countPres (𝒩 : NumeralObject C) (P : Pres C) : Pres C where
  base := 𝒩.N ⊗ P.base
  names := 𝒩.N ⊗ P.names
  cover := 𝒩.N ◁ P.cover
  regular := by
    have : Epi (𝒩.N ◁ P.cover) := inferInstanceAs (Epi ((tensorLeft 𝒩.N).map P.cover))
    exact isRegularEpi_of_epi ρ _

namespace PartialSpan

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable {P PX PU PY : Pres C} {A A' T : C}

omit [Regular C] in
/-- Tagging commutes with interpretation. -/
theorem retag_cover {M M' Y U : C} (qY : M ⟶ Y) (qU : M' ⟶ U) :
    retag 𝒩 M M' ≫ coprod.map (𝒩.N ◁ qY) (𝒩.N ◁ qU) =
      𝒩.N ◁ coprod.map qY qU ≫ retag 𝒩 Y U := by
  refine casesOn_ext (fun T k y => ?_) (fun T k u => ?_)
  · rw [← Category.assoc, retag_inl, Category.assoc, coprod.inl_map, ← Category.assoc,
      lift_whiskerLeft, ← Category.assoc, lift_whiskerLeft, Category.assoc y, coprod.inl_map,
      ← Category.assoc y, retag_inl]
  · rw [← Category.assoc, retag_inr, Category.assoc, coprod.inr_map, ← Category.assoc,
      lift_whiskerLeft, ← Category.assoc, lift_whiskerLeft, Category.assoc u, coprod.inr_map,
      ← Category.assoc u, retag_inr]

/-- Attach the position `r` to the values of a represented partial map: a returned name `d` gives
`(r, d)`, a continuation name `d` gives `(r + 1, d)`. -/
theorem represents_retag {p : A ⟶ P.names} {h : A ⟶ (sumPres ρ PY PU).names}
    {F : P.base ⟶ (L (PY.base ⨿ PU.base)).obj}
    (hF : Represents (L := L) (Q := sumPres ρ PY PU) p h F) (r : P.base ⟶ 𝒩.N) :
    Represents (L := L) (Q := sumPres ρ (countPres ρ 𝒩 PY) (countPres ρ 𝒩 PU)) p
      (lift (p ≫ P.cover ≫ r) h ≫ retag 𝒩 PY.names PU.names)
      (lift r F ≫ PartialMapClassifier.strength L _ _ ≫
        (liftingFunctor hD L).map (retag 𝒩 PY.base PU.base)) where
  value := by
    have hv : (p ≫ P.cover) ≫ F = (h ≫ coprod.map PY.cover PU.cover) ≫
        (L (PY.base ⨿ PU.base)).defined := by
      rw [Category.assoc, Category.assoc]
      exact hF.value
    have := (counted_value hD r F (p ≫ P.cover) _).mpr ⟨_, hv, rfl⟩
    rw [Category.assoc] at this
    refine this.trans ?_
    rw [Category.assoc (lift _ h), ← Category.assoc (retag _ _ _)]
    change _ = _ ≫ (retag 𝒩 PY.names PU.names ≫ coprod.map (𝒩.N ◁ PY.cover) (𝒩.N ◁ PU.cover)) ≫ _
    rw [retag_cover, ← Category.assoc, ← Category.assoc, lift_whiskerLeft, Category.assoc p]
    rfl
  cover T c y hc := by
    obtain ⟨w, hw, -⟩ := (counted_value hD r F (c ≫ P.cover) y).mp hc
    exact hF.cover c w hw

variable {p : A ⟶ (sumPres ρ PX PU).names} {h : A ⟶ (sumPres ρ PY PU).names}
  {f : PX.base ⨿ PU.base ⟶ (L (PY.base ⨿ PU.base)).obj}

/-- The source names of the span for `h_count`: a tagged source over the source of an element. -/
abbrev countLeg (𝒩 : NumeralObject C) (p : A ⟶ (sumPres ρ PX PU).names) :
    pullback p (forgetCount 𝒩 PX.names PU.names) ⟶ PX.names ⨿ (𝒩.N ⊗ PU.names) :=
  pullback.snd p (forgetCount 𝒩 PX.names PU.names)

/-- The output names of the span for `h_count`: a return `d` is sent to `(k, d)`, and a
continuation `d` to `(k + 1, d)`, for the count `k` of the tagged source. -/
abbrev countOut (𝒩 : NumeralObject C) (p : A ⟶ (sumPres ρ PX PU).names)
    (h : A ⟶ (sumPres ρ PY PU).names) :
    pullback p (forgetCount 𝒩 PX.names PU.names) ⟶
      (𝒩.N ⊗ PY.names) ⨿ (𝒩.N ⊗ PU.names) :=
  lift (countLeg 𝒩 p ≫ countAt 𝒩 PX.names PU.names)
    (pullback.fst p (forgetCount 𝒩 PX.names PU.names) ≫ h) ≫ retag 𝒩 PY.names PU.names

omit [Regular C] [MonoidalClosed C] in
/-- Forgetting the count commutes with interpretation. -/
theorem forgetCount_cover {M M' X U : C} (qX : M ⟶ X) (qU : M' ⟶ U) :
    forgetCount 𝒩 M M' ≫ coprod.map qX qU =
      coprod.map qX (𝒩.N ◁ qU) ≫ forgetCount 𝒩 X U := by
  rw [forgetCount, forgetCount, coprod.map_map, coprod.map_map, Category.id_comp,
    Category.comp_id, whiskerLeft_snd]

omit [Regular C] [MonoidalClosed C] in
/-- The count is unchanged by interpretation. -/
theorem countAt_cover {M M' X U : C} (qX : M ⟶ X) (qU : M' ⟶ U) :
    coprod.map qX (𝒩.N ◁ qU) ≫ countAt 𝒩 X U = countAt 𝒩 M M' := by
  rw [countAt, countAt, coprod.map_desc, NumeralObject.comp_zeroAt, whiskerLeft_fst]

/-- **§39: attach the position to each continuation.** From a span which represents `h` this is a
span which represents `h_count`. -/
theorem represents_count (hf : Represents (L := L) p h f) :
    Represents (L := L) (P := sumPres ρ PX (countPres ρ 𝒩 PU))
      (Q := sumPres ρ (countPres ρ 𝒩 PY) (countPres ρ 𝒩 PU))
      (countLeg 𝒩 p) (countOut 𝒩 p h) (countTransition 𝒩 hD f) := by
  have h₁ := represents_restrict (P := sumPres ρ PX (countPres ρ 𝒩 PU)) hf
    (forgetCount 𝒩 PX.names PU.names) (forgetCount 𝒩 PX.base PU.base)
    (forgetCount_cover PX.cover PU.cover)
  have h₂ := represents_retag hD h₁ (countAt 𝒩 PX.base PU.base)
  have e : countLeg 𝒩 p ≫ (sumPres ρ PX (countPres ρ 𝒩 PU)).cover ≫ countAt 𝒩 PX.base PU.base =
      countLeg 𝒩 p ≫ countAt 𝒩 PX.names PU.names :=
    congrArg (countLeg 𝒩 p ≫ ·) (countAt_cover PX.cover PU.cover)
  rw [countOut, ← e]
  exact h₂

variable (L) (𝒩) in
/-- The span of `h_count`, for a span `s` of `h`. -/
def count (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    PartialSpan ρ σ (sumPres ρ PX (countPres ρ 𝒩 PU))
      (sumPres ρ (countPres ρ 𝒩 PY) (countPres ρ 𝒩 PU)) :=
  PartialSpan.ofRepresents _ _ (represents_count (𝒩 := 𝒩) hD (s.represents_denote L))

theorem denote_count (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    (s.count L 𝒩 hD).denote L = countTransition 𝒩 hD (s.denote L) :=
  PartialSpan.denote_ofRepresents L _ _ _

variable (L) in
/-- The witness lists of Proposition 38.6 for the counted transition: at each continuation they
carry its position, and they return the pair of the position and the name of the value. -/
def countedTrace (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    PartialSpan ρ σ PX (countPres ρ 𝒩 PY) :=
  (s.count L 𝒩 hD).trace L hD hb hN

/-- **§39 on arbitrary covers**: the lists with positions denote the counted trace
`x ↦ (ℓ_h(x), y)`. -/
theorem denote_countedTrace (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    (s.countedTrace L hD hb hN).denote L = FiniteReturns.countedTrace 𝒩 hD hb hN (s.denote L) := by
  rw [countedTrace, denote_trace, denote_count, countTransition_trace]

variable (L) in
/-- The projection of a span with values in `N × Y`: forget the number in the output names. -/
def forgetNumber (s : PartialSpan ρ σ P (countPres ρ 𝒩 PY)) : PartialSpan ρ σ P PY :=
  PartialSpan.ofRepresents _ _ (represents_mapOut (Q' := PY) hD (s.represents_denote L)
    (snd 𝒩.N PY.names) (snd 𝒩.N PY.base) (whiskerLeft_snd _ _).symm)

omit [HasFiniteCoproducts C] in
theorem denote_forgetNumber (s : PartialSpan ρ σ P (countPres ρ 𝒩 PY)) :
    (s.forgetNumber L hD).denote L =
      s.denote L ≫ (liftingFunctor hD L).map (snd 𝒩.N PY.base) :=
  PartialSpan.denote_ofRepresents L _ _ _

/-- **Projection recovers the feedback at the level of denotations**: the lists with positions,
after the projection, and the lists of `h` are two representatives of the same class. -/
theorem countedTrace_agree (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    PartialSpan.Agree ((s.countedTrace L hD hb hN).forgetNumber L hD)
      (s.trace L hD hb hN) := by
  rw [agree_iff L, denote_forgetNumber, denote_countedTrace, denote_trace, countedTrace_forget]

/-! ### Iteration -/

/-- A span for each summand gives a span for the copairing. -/
theorem represents_copair {P' : Pres C} {p₁ : A ⟶ P.names} {h₁ : A ⟶ PY.names}
    {p₂ : A' ⟶ P'.names} {h₂ : A' ⟶ PY.names} {f₁ : P.base ⟶ (L PY.base).obj}
    {f₂ : P'.base ⟶ (L PY.base).obj} (H₁ : Represents (L := L) p₁ h₁ f₁)
    (H₂ : Represents (L := L) p₂ h₂ f₂) :
    Represents (L := L) (P := sumPres ρ P P') (Q := PY) (coprod.map p₁ p₂) (coprod.desc h₁ h₂)
      (coprod.desc f₁ f₂) where
  value := by
    refine coprod.hom_ext ?_ ?_
    · have := H₁.value
      simpa [sumPres] using this
    · have := H₂.value
      simpa [sumPres] using this
  cover T c y hc := by
    refine (factors_image (coprod.map p₁ p₂) c).mp
      ((coprod_isDisjointUnion ρ P.names P'.names).cases c (fun S e b hb => ?_)
        (fun S e b hb => ?_))
    · have h : (b ≫ P.cover) ≫ f₁ = (e ≫ y) ≫ (L PY.base).defined := by
        rw [Category.assoc e, ← hc, ← Category.assoc e, ← Category.assoc e, hb]
        simp [sumPres]
      refine (factors_image _ _).mpr ((H₁.cover b _ h).map fun V d ⟨a, ha⟩ =>
        ⟨a ≫ coprod.inl, ?_⟩)
      rw [Category.assoc, coprod.inl_map, ← Category.assoc, ha, Category.assoc, hb]
    · have h : (b ≫ P'.cover) ≫ f₂ = (e ≫ y) ≫ (L PY.base).defined := by
        rw [Category.assoc e, ← hc, ← Category.assoc e, ← Category.assoc e, hb]
        simp [sumPres]
      refine (factors_image _ _).mpr ((H₂.cover b _ h).map fun V d ⟨a, ha⟩ =>
        ⟨a ≫ coprod.inr, ?_⟩)
      rw [Category.assoc, coprod.inr_map, ← Category.assoc, ha, Category.assoc, hb]

variable (L) in
/-- The span of `[f, f]`, for a span `s` of `f : X ⇀ Y + X`. -/
def copair (s : PartialSpan ρ σ PX (sumPres ρ PY PX)) :
    PartialSpan ρ σ (sumPres ρ PX PX) (sumPres ρ PY PX) :=
  PartialSpan.ofRepresents _ _ (represents_copair (PY := sumPres ρ PY PX)
    (s.represents_denote L) (s.represents_denote L))

theorem denote_copair (s : PartialSpan ρ σ PX (sumPres ρ PY PX)) :
    (s.copair L).denote L = coprod.desc (s.denote L) (s.denote L) :=
  PartialSpan.denote_ofRepresents L _ _ _

variable (L) in
/-- The witness lists for the iteration of `f`, with the position attached to each update. -/
def countedIterate (s : PartialSpan ρ σ PX (sumPres ρ PY PX)) :
    PartialSpan ρ σ PX (countPres ρ 𝒩 PY) :=
  (s.copair L).countedTrace L hD hb hN

/-- **§39 on arbitrary covers, for iteration**: the lists with positions return `(k, y)` at `x`
exactly when `f` returns `y` from `x` after `k` updates. -/
theorem denote_countedIterate (s : PartialSpan ρ σ PX (sumPres ρ PY PX)) (x : T ⟶ PX.base)
    (k : T ⟶ 𝒩.N) (y : T ⟶ PY.base) :
    x ≫ (s.countedIterate L hD hb hN).denote L = lift k y ≫ (L (𝒩.N ⊗ PY.base)).defined ↔
      ReturnsIn L 𝒩 (s.denote L) k x y := by
  rw [countedIterate, denote_countedTrace, denote_copair, ← countTransition_trace]
  exact countTransition_copair hD hb hN (s.denote L) x k y

/-- **Projection recovers the iteration at the level of denotations.** -/
theorem countedIterate_agree (s : PartialSpan ρ σ PX (sumPres ρ PY PX)) :
    PartialSpan.Agree ((s.countedIterate L hD hb hN).forgetNumber L hD)
      (s.iterate L hD hb hN) := by
  rw [agree_iff L, denote_forgetNumber, countedIterate, denote_countedTrace, denote_copair,
    denote_iterate, countedTrace_forget, traceMap_copair]

end PartialSpan

end EffectiveDomainTheory
