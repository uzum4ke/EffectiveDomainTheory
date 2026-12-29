import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedHistories
import EffectiveDomainTheory.PartialFunctions.Guarded.MarkedExecution
import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnMaps

/-!
# The guarded term for finite returns (§36)

Let `f : X → L_Σ(Y + X)` and let `M = [X, L_Σ Y]_Σ` for the discrete algebra structures. The
monotone map `Φ_f(a) = [η_Y, a]⋆ f` (`FiniteReturns.returnStep`, `FiniteReturns.returnStep_apply`)
acts entrywise on histories. The guarded term of

  `▷Hist M → ▷Hist M → Hist M`,  first `▷Hist Φ_f`, then `σ_M`,

is a complete history `a` (`FiniteReturns.returnHistory`).

* Its terms are `a₀ = ⊥` and `a_{n+1} = Φ_f(a_n)`, that is the approximants
  (`FiniteReturns.term_returnHistory`).
* **`a_n(x)` is defined precisely for `x ∈ G_n` with `o_{f,n}(x)` tagged, and its value is the
  second coordinate** (`FiniteReturns.returnHistory_tagged`). Thus `dom a_n = ∑_{k<n} R_k(f)`
  (`FiniteReturns.extent_returnHistory`).
* **`s_M(a) = Res(Run(f)) = f‡`** (`FiniteReturns.returnHistory_sup`).
* Applying this to `k_h` and restricting to `X` compares the guarded term with `GExec_U(h)` and with
  the feedback (`FiniteReturns.returnHistory_enterStep_tagged`,
  `FiniteReturns.returnHistory_enterStep_sup`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic NumeralObject FiniteSums InverseDiagram
open Admitted Partial AlgebraIteration DiscreteFeedback
open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C]
variable {S T Γ X Y U : C} {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}

namespace FiniteReturns

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## The step `Φ_f` -/

/-- The arrow of `Φ_f` on `M ≅ (L_Σ Y)^X`. -/
def stepArrow : (partialMaps L hD X Y).A.carrier ⟶ (partialMaps L hD X Y).A.carrier :=
  (partialMapsIso L hD X Y).hom ≫ unfolding hD f ≫ (partialMapsIso L hD X Y).inv

variable {f}

theorem value_stepArrow (a : T ⟶ (partialMaps L hD X Y).A.carrier) (x : T ⟶ X) :
    valueOf hD (a ≫ stepArrow hD f) x =
      lift x (a ≫ (partialMapsIso L hD X Y).hom ≫ unfolding hD f) ≫ (ihom.ev X).app (L Y).obj := by
  rw [← app_partialMapsIso, stepArrow]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem value_step_of {a : T ⟶ (partialMaps L hD X Y).A.carrier} {x : T ⟶ X}
    {w : T ⟶ Y ⨿ X} (h : x ≫ f = w ≫ (L (Y ⨿ X)).defined) :
    valueOf hD (a ≫ stepArrow hD f) x = lift (a ≫ (partialMapsIso L hD X Y).hom) w ≫
      casesOn (snd _ _ ≫ (L Y).defined)
        (lift (snd _ _) (fst _ _) ≫ (ihom.ev X).app (L Y).obj) := by
  have e : lift x (a ≫ (partialMapsIso L hD X Y).hom) ≫
      PartialMapClassifier.pairWith L (snd X _) (fst X _ ≫ f) =
        lift (a ≫ (partialMapsIso L hD X Y).hom) w ≫ (L _).defined :=
    (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [lift_snd, lift_fst], by rw [lift_fst_assoc, lift_snd, h]⟩
  rw [value_stepArrow, ← Category.assoc a, unfolding, lift_curry_ev, ← Category.assoc, e,
    Category.assoc, unit_bind]

/-- `Φ_f(a)(x) = η(y)` when `f` returns `y` at `x`. -/
theorem Returns.value_step {x : T ⟶ X} {y : T ⟶ Y} (h : Returns L f x y)
    (a : T ⟶ (partialMaps L hD X Y).A.carrier) :
    valueOf hD (a ≫ stepArrow hD f) x = y ≫ (L Y).defined := by
  rw [value_step_of hD h, lift_inl_casesOn, lift_snd_assoc]

/-- `Φ_f(a)(x) = a(x')` when `f` continues with `x'` at `x`. -/
theorem Continues.value_step {x x' : T ⟶ X} (h : Continues L f x x')
    (a : T ⟶ (partialMaps L hD X Y).A.carrier) :
    valueOf hD (a ≫ stepArrow hD f) x = valueOf hD a x' := by
  rw [value_step_of hD h, lift_inr_casesOn, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    ← app_partialMapsIso]
  rfl

theorem exists_step_of_value {a : T ⟶ (partialMaps L hD X Y).A.carrier} {x : T ⟶ X} {y : T ⟶ Y}
    (h : valueOf hD (a ≫ stepArrow hD f) x = y ≫ (L Y).defined) :
    ∃ w : T ⟶ Y ⨿ X, x ≫ f = w ≫ (L (Y ⨿ X)).defined := by
  rw [value_stepArrow, ← Category.assoc a, unfolding, lift_curry_ev, ← Category.assoc,
    bind_value] at h
  obtain ⟨p, hp, -⟩ := h
  have k := ((PartialMapClassifier.pairWith_value L _ _ _ _).mp hp).2
  rw [lift_fst_assoc] at k
  exact ⟨_, k⟩

theorem comp_value_step (d : S ⟶ T) (a : T ⟶ (partialMaps L hD X Y).A.carrier) (x : T ⟶ X) :
    d ≫ valueOf hD (a ≫ stepArrow hD f) x = valueOf hD ((d ≫ a) ≫ stepArrow hD f) (d ≫ x) := by
  rw [comp_valueOf, Category.assoc]

theorem stepArrow_mono {a b : T ⟶ (partialMaps L hD X Y).A.carrier}
    (h : (partialMaps L hD X Y).A.relates a b) :
    (partialMaps L hD X Y).A.relates (a ≫ stepArrow hD f) (b ≫ stepArrow hD f) := by
  rw [partialMaps_relates] at h ⊢
  intro S e x y hy
  rw [← Category.assoc] at hy ⊢
  obtain ⟨w, hw⟩ := exists_step_of_value hD hy
  refine step_eq hw (fun V d y' hr => ?_) fun V d x' hc => ?_
  · refine ((comp_value_step hD _ _ _).trans (hr.value_step hD _)).trans ?_
    exact ((comp_value_step hD _ _ _).trans (hr.value_step hD _)).symm.trans (congrArg (d ≫ ·) hy)
  · refine ((comp_value_step hD _ _ _).trans (hc.value_step hD _)).trans ?_
    have hy' := ((comp_value_step hD _ _ _).trans (hc.value_step hD _)).symm.trans
      (congrArg (d ≫ ·) hy)
    rw [← Category.assoc, ← Category.assoc] at hy' ⊢
    exact h (d ≫ e) x' (d ≫ y) hy'

variable (f) in
/-- **`Φ_f(a) = [η_Y, a]⋆ f`**, a monotone endomap of `M = [X, L_Σ Y]_Σ`. -/
def returnStep : (partialMaps L hD X Y).A ⟶ (partialMaps L hD X Y).A :=
  OmegaFunctor.ofArrow (stepArrow hD f) fun _ _ _ h => stepArrow_mono hD h

/-- `Φ_f` sends the element of `M` with values `g` to the one with values `[η_Y, g]⋆ f`. -/
theorem returnStep_apply {a : 𝟙_ C ⟶ (partialMaps L hD X Y).A.carrier} {g : X ⟶ (L Y).obj}
    (ha : ∀ ⦃T : C⦄ (x : T ⟶ X), valueOf hD (toUnit T ≫ a) x = x ≫ g) (x : T ⟶ X) :
    valueOf hD ((toUnit T ≫ a) ≫ (returnStep hD f).arrow) x =
      x ≫ f ≫ bind hD L (coprod.desc (L Y).defined g) := by
  change valueOf hD (_ ≫ stepArrow hD f) x = _
  refine PartialMapClassifier.hom_ext _ fun {V} d y => ?_
  have key : ∀ (w : V ⟶ Y ⨿ X), (d ≫ x) ≫ f = w ≫ (L (Y ⨿ X)).defined →
      d ≫ valueOf hD ((toUnit T ≫ a) ≫ stepArrow hD f) x =
        d ≫ x ≫ f ≫ bind hD L (coprod.desc (L Y).defined g) := by
    intro w hw
    refine step_eq hw (fun W c y' hr => ?_) fun W c x' hc => ?_
    · refine ((congrArg (c ≫ ·) (comp_value_step hD _ _ _)).trans
        ((comp_value_step hD _ _ _).trans (hr.value_step hD _))).trans ?_
      have k := hr.bind hD (coprod.desc (L Y).defined g)
      rw [coprod.inl_desc] at k
      simpa only [Category.assoc] using k.symm
    · refine ((congrArg (c ≫ ·) (comp_value_step hD _ _ _)).trans
        ((comp_value_step hD _ _ _).trans (hc.value_step hD _))).trans ?_
      have k := hc.bind hD (coprod.desc (L Y).defined g)
      rw [coprod.inr_desc, ← ha x'] at k
      rw [← Category.assoc, ← Category.assoc, toUnit_unique ((c ≫ d) ≫ toUnit T) (toUnit W)]
      simpa only [Category.assoc] using k.symm
  constructor
  · intro h
    have h' := h
    rw [comp_valueOf, ← Category.assoc] at h'
    obtain ⟨w, hw⟩ := exists_step_of_value hD h'
    rwa [← key w hw]
  · intro h
    have h' := h
    rw [← Category.assoc] at h'
    obtain ⟨w, hw⟩ := exists_step_of_bind hD h'
    rwa [key w hw]

/-! ## The guarded term -/

variable (L) in
/-- The undefined map, the least element of `M`. -/
def undefinedElement (X Y : C) : 𝟙_ C ⟶ (partialMaps L hD X Y).A.carrier :=
  (partialMaps_least (L := L) (X := X) (Y := Y) hD hb).choose

omit [HasFiniteCoproducts C] in
theorem undefinedElement_le (a : T ⟶ (partialMaps L hD X Y).A.carrier) :
    (partialMaps L hD X Y).A.relates (toUnit T ≫ undefinedElement L hD hb X Y) a :=
  (partialMaps_least hD hb).choose_spec.1 a

omit [HasFiniteCoproducts C] in
theorem value_undefinedElement (x : T ⟶ X) :
    valueOf hD (toUnit T ≫ undefinedElement L hD hb X Y) x = toUnit T ≫ undefined L hD hb Y :=
  (partialMaps_least hD hb).choose_spec.2 x

variable (𝒩) in
/-- **The guarded term for finite returns**, the unique solution of
`a = σ_M (▷Hist Φ_f)(next a)`, as a complete history of `M`. -/
def returnHistory (f : X ⟶ (L (Y ⨿ X)).obj) : 𝟙_ C ⟶ Complete (𝟙_ C) 𝒩 (partialMaps L hD X Y).A :=
  guardedHistory 𝒩 (fun _ a => undefinedElement_le hD hb a) (fst _ _ ≫ (returnStep hD f).arrow)
    (isMonotoneOver_fst (returnStep hD f))

theorem term_returnHistory_zero (t : T ⟶ 𝟙_ C) : term (t ≫ returnHistory 𝒩 hD hb f) (𝒩.zeroAt T) =
    toUnit T ≫ undefinedElement L hD hb X Y := term_guardedHistory_zero _ _ _ t

theorem term_returnHistory_succ (t : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) :
    term (t ≫ returnHistory 𝒩 hD hb f) (n ≫ 𝒩.succ) =
      term (t ≫ returnHistory 𝒩 hD hb f) n ≫ (returnStep hD f).arrow := by
  have k := term_guardedHistory_succ (𝒩 := 𝒩) (fun _ a => undefinedElement_le hD hb a)
    (fst _ _ ≫ (returnStep hD f).arrow) (isMonotoneOver_fst (returnStep hD f)) t n
  rwa [lift_fst_assoc] at k

/-- Under `M ≅ (L_Σ Y)^X` the terms are the stages of the iteration of `Φ_f` at `⊥`. -/
theorem term_returnHistory_iso (t : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) :
    term (t ≫ returnHistory 𝒩 hD hb f) n ≫ (partialMapsIso L hD X Y).hom =
      lift n t ≫ approxStages 𝒩 hD hb f := by
  have k : terms (returnHistory 𝒩 hD hb f) ≫ (partialMapsIso L hD X Y).hom =
      approxStages 𝒩 hD hb f := by
    refine 𝒩.iter_unique _ _ _ (fun S t => ?_) fun S n t => ?_
    · rw [← Category.assoc, terms_app, term_returnHistory_zero]
      refine FunctionValue.app_ext fun V e x => ?_
      rw [← Category.assoc, app_partialMapsIso, ← Category.assoc, toUnit_unique (e ≫ _) (toUnit V),
        value_undefinedElement, FunctionValue.app, ← Category.assoc, lift_curry_ev,
        ← Category.assoc, toUnit_unique (lift x (e ≫ t) ≫ _) (toUnit V)]
    · rw [← Category.assoc, terms_app, term_returnHistory_succ, ← Category.assoc,
        ← Category.assoc (lift n t) (terms _), terms_app]
      change (_ ≫ stepArrow hD f) ≫ _ = _
      rw [stepArrow]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← k, ← Category.assoc, terms_app]

/-- **The terms of the guarded term are the approximants** `a_n` of `f‡`. -/
theorem term_returnHistory (t : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    valueOf hD (term (t ≫ returnHistory 𝒩 hD hb f) n) x = lift n x ≫ approx 𝒩 hD hb f := by
  rw [← app_partialMapsIso, term_returnHistory_iso, lift_approx, toUnit_unique t (toUnit T)]
  rfl

/-! ## Comparison with the marked run -/

/-- **`a_n(x)` is defined precisely for `x ∈ G_n` with `o_{f,n}(x)` tagged, and its value is the
second coordinate.** -/
theorem returnHistory_tagged (t : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    valueOf hD (term (t ≫ returnHistory 𝒩 hD hb f) n) x = y ≫ (L Y).defined ↔
      ∃ w : T ⟶ (Run L 𝒩 f).total, w ≫ (Run L 𝒩 f).stage = n ∧ w ≫ (Run L 𝒩 f).base = x ∧
        ∃ k : T ⟶ 𝒩.N, HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y := by
  rw [term_returnHistory, approx_value]
  constructor
  · rintro ⟨k, hk, hr⟩
    obtain ⟨w, hs, hx⟩ := ((run_hasExtent L 𝒩 f).factors_iff n x).mp
      (finishedBy_running 𝒩 hD hb f ((factors_finishedBy 𝒩 hD hb f n x).mpr ⟨k, y, hk, hr⟩))
    exact ⟨w, hs, hx, k, (returnObservation_hasTag w k y).mpr (by rw [hs, hx]; exact ⟨hr, hk⟩)⟩
  · rintro ⟨w, rfl, rfl, k, hk⟩
    obtain ⟨hr, hk⟩ := (returnObservation_hasTag w k y).mp hk
    exact ⟨k, hk, hr⟩

/-- **`dom a_n = ∑_{k<n} R_k(f)`**, uniformly in `n`. -/
theorem extent_returnHistory :
    Partial.extent (valueOf hD (term (toUnit _ ≫ returnHistory 𝒩 hD hb f) (fst 𝒩.N X))
      (snd 𝒩.N X)) = (runFamily 𝒩 hD hb f).completedBy := by
  rw [term_returnHistory, lift_fst_snd, Category.id_comp, completedBy_runFamily]
  rfl

variable (hN : Overt ρ σ 𝒩.N)

/-- **`s_M(a) = Res(Run(f)) = f‡`.** -/
theorem returnHistory_sup (x : T ⟶ X) :
    valueOf hD ((toUnit T ≫ returnHistory 𝒩 hD hb f) ≫
        historySup (𝟙_ C) hN (partialMaps L hD X Y)) x =
      x ≫ (runFamily 𝒩 hD hb f).eventualResult L hN := by
  rw [eventualResult_run]
  refine PartialMapClassifier.hom_ext _ fun {V} d y => ?_
  rw [← Category.assoc d x, comp_valueOf, ← Category.assoc d, ← Category.assoc d,
    toUnit_unique (d ≫ toUnit T) (toUnit V)]
  refine (isChainSup_partialMaps_iff hD hN (terms_increasing _)
    (historySup_isSup hN (partialMaps L hD X Y) (toUnit V ≫ returnHistory 𝒩 hD hb f))
      (d ≫ x) y).trans ?_
  constructor
  · rintro ⟨S, e, he, n, hn⟩
    rw [terms_app, ← Category.assoc, term_returnHistory] at hn
    have k := (iterate_eq_union 𝒩 hD hb f hN (e ≫ d ≫ x) (e ≫ y)).mpr ⟨n, hn⟩
    exact (cancel_epi e).mp (by simpa only [Category.assoc] using k)
  · intro h
    obtain ⟨n, hn⟩ := (iterate_eq_union 𝒩 hD hb f hN (d ≫ x) y).mp h
    refine Locally.here ⟨n, ?_⟩
    rw [terms_app, ← Category.assoc, term_returnHistory, Category.id_comp, Category.id_comp, hn]

/-! ## Feedback -/

section Feedback

variable (h : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- **The guarded term of `k_h`, restricted to `X`, is the completed part of `GExec_U(h)`** at every
stage. -/
theorem returnHistory_enterStep_tagged (t : T ⟶ 𝟙_ C) (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    valueOf hD (term (t ≫ returnHistory 𝒩 hD hb (enterStep hD h)) n) (x ≫ coprod.inl) =
        y ≫ (L Y).defined ↔
      ∃ w : T ⟶ (guardedExec 𝒩 hD hb h).total, w ≫ (guardedExec 𝒩 hD hb h).stage = n ∧
        w ≫ (guardedExec 𝒩 hD hb h).base = x ∧
          ∃ k : T ⟶ 𝒩.N, HasTag (w ≫ (execObservation 𝒩 hD hb h).arrow) k y := by
  rw [term_returnHistory, approx_value]
  constructor
  · rintro ⟨k, hk, hr⟩
    have hp := (enterStep_returnsIn hD hb h k x y).mp hr
    obtain ⟨w, hs, hx⟩ := ((guardedExec_hasExtent 𝒩 hD hb h).factors_iff n x).mp (by
      rw [guardedExtent_enterStep, holds_pull, lift_whiskerLeft]
      exact finishedBy_running 𝒩 hD hb _
        ((factors_finishedBy 𝒩 hD hb _ n _).mpr ⟨k, y, hk, hr⟩))
    exact ⟨w, hs, hx, k, (execObservation_hasTag hD hb h w k y).mpr
      (by rw [hs, hx]; exact ⟨hp, hk⟩)⟩
  · rintro ⟨w, rfl, rfl, k, hk⟩
    obtain ⟨hr, hk⟩ := (execObservation_hasTag hD hb h w k y).mp hk
    exact ⟨k, hk, (enterStep_returnsIn hD hb h k _ y).mpr hr⟩

/-- **Its supremum, restricted to `X`, is `Res(GExec_U(h)) = Tr^U_+(h)`.** -/
theorem returnHistory_enterStep_sup (x : T ⟶ X) :
    valueOf hD ((toUnit T ≫ returnHistory 𝒩 hD hb (enterStep hD h)) ≫
        historySup (𝟙_ C) hN (partialMaps L hD (X ⨿ U) Y)) (x ≫ coprod.inl) =
      x ≫ (execFamily 𝒩 hD hb h).eventualResult L hN := by
  rw [returnHistory_sup, eventualResult_run, eventualResult_exec]
  refine PartialMapClassifier.hom_ext _ fun {V} d y => ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, iterate_value,
    TraceHistory.traceMap_iff_pathMap]
  exact exists_congr fun n => enterStep_returnsIn hD hb h n (d ≫ x) y

end Feedback

end FiniteReturns

end EffectiveDomainTheory
