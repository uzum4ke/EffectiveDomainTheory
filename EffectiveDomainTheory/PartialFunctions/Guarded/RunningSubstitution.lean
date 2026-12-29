import EffectiveDomainTheory.PartialFunctions.Guarded.RunningStages

/-!
# Running processes under substitution (Proposition 34.22)

Let `r : Z → X` and `k : Z → L_Σ(Y + Z)` with `f ∘ r = L_Σ(Y + r) ∘ k`. The branches of `k` are the
pullbacks of the branches of `f`, so the constructions of Proposition 34.22 are stable under
pullback.

* `G_n(k) = r*(G_n(f))` (`FiniteReturns.running_uniform`), so `r*(Run f) ≅ Run k`
  (`FiniteReturns.runBaseChange`).
* `r*(Ψ_f E) ≅ Ψ_k(r*E)` for every `E` (`FiniteReturns.stepBaseChange`).
* The isomorphism `Run(f) ≅ ▷_X Ψ_f(Run(f))` is natural: its pullback along `r` corresponds to the
  isomorphism for `k` (`FiniteReturns.runFixed_natural`).
* Substitution of a parameter `u : Δ → Γ` in `f : Γ × X → L_Σ(Y + X)` is the case `r = u × X`
  (`FiniteReturns.runParameter`, `FiniteReturns.runParameter_natural`).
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
variable {S T U V W X Y Z Γ Δ : C}

namespace InverseDiagram

variable {𝒩 : NumeralObject C} {A B : InverseDiagram 𝒩 X}

/-- A monic morphism through which every element of the target factors is an isomorphism. -/
def isoOfMono (φ : A ⟶ B) [Mono φ.arrow]
    (h : (Subobject.mk φ.arrow).Factors (𝟙 B.total)) : A ≅ B :=
  have k : ∃ g : B.total ⟶ A.total, g ≫ φ.arrow = 𝟙 _ := (Subobject.mk_factors_iff _ _).mp h
  isoOfArrow φ k.choose ((cancel_mono φ.arrow).mp (by
    rw [Category.assoc, k.choose_spec, Category.comp_id, Category.id_comp])) k.choose_spec

@[simp] theorem isoOfMono_hom (φ : A ⟶ B) [Mono φ.arrow]
    (h : (Subobject.mk φ.arrow).Factors (𝟙 B.total)) : (isoOfMono φ h).hom = φ := rfl

end InverseDiagram

namespace FiniteReturns

open InverseDiagram

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C}

/-! ## Substitution -/

section Substitution

variable (hD : IsDominance ρ σ)
variable {f : X ⟶ (L (Y ⨿ X)).obj} {k : Z ⟶ (L (Y ⨿ Z)).obj} {r : Z ⟶ X}

/-- One step is transported by commuting equations. -/
theorem runStep_uniform (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r))
    (Q : Subobject (Γ ⊗ X)) (γ : T ⟶ Γ) (z : T ⟶ Z) :
    (runStep L f Q).Factors (lift γ (z ≫ r)) ↔
      (runStep L k (pull (Γ ◁ r) Q)).Factors (lift γ z) := by
  constructor
  · intro hx
    refine runStep_cases hx (fun S e y hy => ?_) (fun S e x' hc hq => ?_)
    · rw [← Category.assoc, returns_uniform hD h] at hy
      rw [comp_lift]
      exact runStep_return _ _ hy
    · rw [← Category.assoc, continues_uniform hD h] at hc
      obtain ⟨z', hz', rfl⟩ := hc
      rw [comp_lift]
      refine runStep_continue hz' ?_
      rwa [holds_pull, lift_whiskerLeft]
  · intro hz
    refine runStep_cases hz (fun S e y hy => ?_) (fun S e z' hc hq => ?_)
    · rw [comp_lift, ← Category.assoc]
      exact runStep_return _ _ ((returns_uniform hD h _ _).mpr hy)
    · rw [holds_pull, lift_whiskerLeft] at hq
      rw [comp_lift, ← Category.assoc]
      exact runStep_continue ((continues_uniform hD h _ _).mpr ⟨z', hc, rfl⟩) hq

/-- **The stages are stable under substitution**: `G_n(k) = r*(G_n(f))`. -/
theorem running_uniform (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    pull (𝒩.N ◁ r) (running L 𝒩 f) = running L 𝒩 k :=
  running_unique L 𝒩 k _
    (fun T z => by
      rw [holds_pull, lift_whiskerLeft]
      exact running_zero _)
    (fun T n z => by
      rw [holds_pull, lift_whiskerLeft, running_succ, runStep_uniform hD h])

theorem baseChange_run_hasExtent (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    HasExtent (baseChange r (Run L 𝒩 f)) (running L 𝒩 k) := by
  rw [← running_uniform hD h]
  exact (run_hasExtent L 𝒩 f).baseChange r

/-- **The running process is stable under substitution**: `r*(Run f) ≅ Run k`. -/
def runBaseChange (h : r ≫ f =
      k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r)) :
    baseChange r (Run L 𝒩 f) ≅ Run L 𝒩 k :=
  (baseChange_run_hasExtent hD h).iso (run_hasExtent L 𝒩 k)

/-! ### Substitution in the step functor -/

section Step

variable {hD} (h : r ≫ f =
  k ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) r))

include h in
/-- `P_Y(k) → P_Y(f)` over `r`. -/
theorem exists_exitLift : ∃ p : (exitDomain L k : C) ⟶ (exitDomain L f : C),
    p ≫ (exitDomain L f).arrow = (exitDomain L k).arrow ≫ r := by
  have hd := (factors_exitDomain L f ((exitDomain L k).arrow ≫ r)).mpr
    ⟨_, (returns_uniform hD h _ _).mpr (exitValue_returns L k)⟩
  exact ⟨(exitDomain L f).factorThru _ hd, Subobject.factorThru_arrow _ _ _⟩

/-- `P_Y(k) → P_Y(f)` over `r`. -/
def exitLift : (exitDomain L k : C) ⟶ (exitDomain L f : C) := (exists_exitLift h).choose

theorem exitLift_arrow : exitLift h ≫ (exitDomain L f).arrow = (exitDomain L k).arrow ≫ r :=
  (exists_exitLift h).choose_spec

include h in
/-- `P_X(k) → P_X(f)` over `r`, compatibly with the continuation maps. -/
theorem exists_stepLift : ∃ p : (stepDomain L k : C) ⟶ (stepDomain L f : C),
    p ≫ (stepDomain L f).arrow = (stepDomain L k).arrow ≫ r ∧
      p ≫ nextState L f = nextState L k ≫ r := by
  have hc : Continues L f ((stepDomain L k).arrow ≫ r) (nextState L k ≫ r) :=
    (continues_uniform hD h _ _).mpr ⟨_, nextState_continues L k, rfl⟩
  have hd := (factors_stepDomain L f ((stepDomain L k).arrow ≫ r)).mpr ⟨_, hc⟩
  refine ⟨(stepDomain L f).factorThru _ hd, Subobject.factorThru_arrow _ _ _, ?_⟩
  rw [comp_nextState, Subobject.factorThru_arrow]
  exact hc

/-- `P_X(k) → P_X(f)` over `r`. -/
def stepLift : (stepDomain L k : C) ⟶ (stepDomain L f : C) := (exists_stepLift h).choose

theorem stepLift_arrow : stepLift h ≫ (stepDomain L f).arrow = (stepDomain L k).arrow ≫ r :=
  (exists_stepLift h).choose_spec.1

theorem stepLift_next : stepLift h ≫ nextState L f = nextState L k ≫ r :=
  (exists_stepLift h).choose_spec.2

/-- `ΔP_Y(k) → ΔP_Y(f)` over `r`. -/
def returnLift : dependentSum r (constant 𝒩 (exitDomain L k).arrow) ⟶
    constant 𝒩 (exitDomain L f).arrow :=
  toConstant _ ((snd _ _ : 𝒩.N ⊗ (exitDomain L k : C) ⟶ _) ≫ exitLift h)
    (by
      rw [Category.assoc, exitLift_arrow, ← Category.assoc]
      rfl)
    fun T a b m hr => by
      have hr' : (constant 𝒩 (exitDomain L k).arrow).Res a m b := hr
      have e : b = lift m ((a : T ⟶ 𝒩.N ⊗ (exitDomain L k : C)) ≫ snd _ _) :=
        ((constant_res _ a m b).mp hr').2
      have e' : (b : T ⟶ 𝒩.N ⊗ (exitDomain L k : C)) ≫ snd _ _ = a ≫ snd _ _ := by
        rw [e, lift_snd]
      exact (reassoc_of% e') _

theorem lift_returnLift (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L k : C)) :
    (lift n p : T ⟶ 𝒩.N ⊗ (exitDomain L k : C)) ≫ (returnLift (𝒩 := 𝒩) h).arrow =
      lift n (p ≫ exitLift h) := by
  change lift n p ≫ lift (fst _ _) (snd _ _ ≫ exitLift h) = _
  rw [comp_lift, lift_fst, lift_snd_assoc]

variable (E : InverseDiagram 𝒩 X)

/-- `Σ (Δν_k)* (r*E) → Σ (Δν_f)* E` over `r`. -/
def continueLift : dependentSum r (dependentSum (stepDomain L k).arrow
      (baseChange (nextState L k) (baseChange r E))) ⟶
    dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E) where
  arrow := baseLift (nextState L f) (baseProj (nextState L k) (baseChange r E) ≫ baseProj r E)
    ((baseChange (nextState L k) (baseChange r E)).base ≫ stepLift h) (by
      rw [Category.assoc, baseProj_base, ← Category.assoc, baseProj_base, Category.assoc,
        Category.assoc, stepLift_next])
  stage := by
    refine (baseLift_stage _ _ _ _).trans ?_
    rw [Category.assoc, baseProj_stage, baseProj_stage]
    rfl
  base := by
    refine (baseLift_base_assoc _ _ _ _ _).trans ?_
    rw [Category.assoc, stepLift_arrow, ← Category.assoc]
    rfl
  natural T a b m hr := by
    have hr' : (baseChange (nextState L k) (baseChange r E)).Res a m b := hr
    refine (baseChange_res (nextState L f) _ _ _).mpr ⟨?_, ?_⟩
    · rw [Category.assoc, baseLift_proj, Category.assoc, baseLift_proj, ← Category.assoc,
        ← Category.assoc]
      exact baseProj_res r (baseProj_res (nextState L k) hr')
    · rw [Category.assoc, baseLift_base, Category.assoc, baseLift_base, ← Category.assoc,
        ← Category.assoc, hr'.base]

theorem lift_continueLift (p : T ⟶ (stepDomain L k : C)) (v : T ⟶ (baseChange r E).total)
    (hv : v ≫ (baseChange r E).base = p ≫ nextState L k)
    (hv' : (v ≫ baseProj r E) ≫ E.base = (p ≫ stepLift h) ≫ nextState L f) :
    baseLift (nextState L k) v p hv ≫ (continueLift h E).arrow =
      baseLift (nextState L f) (v ≫ baseProj r E) (p ≫ stepLift h) hv' := by
  refine baseChange_hom_ext (nextState L f) ?_ ?_
  · rw [baseLift_proj]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => _ ≫ t) (baseLift_proj _ _ _ _)).trans ?_
    rw [baseLift_proj_assoc]
  · rw [baseLift_base]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => _ ≫ t) (baseLift_base _ _ _ _)).trans ?_
    rw [baseLift_base_assoc]

/-- The comparison `Ψ_k(r*E) → r*(Ψ_f E)`. -/
def stepBaseChangeHom : stepDiagram L 𝒩 k (baseChange r E) ⟶ baseChange r (stepDiagram L 𝒩 f E) :=
  sumDesc ρ (dependentSumEquiv r _ _ (returnLift h ≫ sumInl ρ _ _))
    (dependentSumEquiv r _ _ (continueLift h E ≫ sumInr ρ _ _))

theorem stepReturn_baseChange (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L k : C)) :
    (stepReturn (baseChange r E) n p ≫ (stepBaseChangeHom h E).arrow) ≫ baseProj r _ =
      stepReturn E n (p ≫ exitLift h) := by
  let A := constant 𝒩 (exitDomain L k).arrow
  let B := dependentSum (stepDomain L k).arrow (baseChange (nextState L k) (baseChange r E))
  let g : dependentSum r A ⟶ stepDiagram L 𝒩 f E := returnLift h ≫ sumInl ρ _ _
  have e₁ : (sumInl ρ A B).arrow ≫ (stepBaseChangeHom h E).arrow =
      (dependentSumEquiv r A (stepDiagram L 𝒩 f E) g).arrow :=
    congrArg Hom.arrow (sumInl_desc ρ _ _)
  have e₂ : (dependentSumEquiv r A (stepDiagram L 𝒩 f E) g).arrow ≫ baseProj r _ = g.arrow :=
    toBaseChange_proj r g.arrow g.stage g.base g.natural
  have e₃ : (stepReturn (baseChange r E) n p ≫ (stepBaseChangeHom h E).arrow) ≫ baseProj r _ =
      (lift n p : T ⟶ 𝒩.N ⊗ (exitDomain L k : C)) ≫ g.arrow := by
    rw [← e₂, ← e₁]
    simp only [stepReturn, branchLeft, Category.assoc, A, B]
  refine e₃.trans ?_
  change lift n p ≫ (returnLift h).arrow ≫ _ = _
  rw [← Category.assoc, lift_returnLift]
  rfl

theorem stepContinue_baseChange (p : T ⟶ (stepDomain L k : C)) (v : T ⟶ (baseChange r E).total)
    (hv : v ≫ (baseChange r E).base = p ≫ nextState L k)
    (hv' : (v ≫ baseProj r E) ≫ E.base = (p ≫ stepLift h) ≫ nextState L f) :
    (stepContinue p v hv ≫ (stepBaseChangeHom h E).arrow) ≫ baseProj r _ =
      stepContinue (𝒩 := 𝒩) (p ≫ stepLift h) (v ≫ baseProj r E) hv' := by
  let A := constant 𝒩 (exitDomain L k).arrow
  let B := dependentSum (stepDomain L k).arrow (baseChange (nextState L k) (baseChange r E))
  let g : dependentSum r B ⟶ stepDiagram L 𝒩 f E := continueLift h E ≫ sumInr ρ _ _
  have e₁ : (sumInr ρ A B).arrow ≫ (stepBaseChangeHom h E).arrow =
      (dependentSumEquiv r B (stepDiagram L 𝒩 f E) g).arrow :=
    congrArg Hom.arrow (sumInr_desc ρ _ _)
  have e₂ : (dependentSumEquiv r B (stepDiagram L 𝒩 f E) g).arrow ≫ baseProj r _ = g.arrow :=
    toBaseChange_proj r g.arrow g.stage g.base g.natural
  have e₃ : (stepContinue p v hv ≫ (stepBaseChangeHom h E).arrow) ≫ baseProj r _ =
      baseLift (nextState L k) v p hv ≫ g.arrow := by
    rw [← e₂, ← e₁]
    simp only [stepContinue, branchRight, Category.assoc, A, B]
  refine e₃.trans ?_
  change baseLift (nextState L k) v p hv ≫ (continueLift h E).arrow ≫ _ = _
  rw [← Category.assoc, lift_continueLift h E p v hv hv']
  rfl

/-- The comparison `Ψ_k(r*E) → r*(Ψ_f E)` is monic. -/
theorem mono_stepBaseChangeHom : Mono (stepBaseChangeHom (𝒩 := 𝒩) h E).arrow := ⟨fun a b hab => by
  refine stepDiagram_ext_of ?_ ?_ (fun S e p v v' hv hv' ha hb => ?_)
  · rw [← stage_comp (stepBaseChangeHom h E) a, hab, stage_comp]
  · rw [← base_comp (stepBaseChangeHom h E) a, hab, base_comp]
  · have k₁ : ∀ (v : S ⟶ (baseChange r E).total), v ≫ (baseChange r E).base = p ≫ nextState L k →
        (v ≫ baseProj r E) ≫ E.base = (p ≫ stepLift h) ≫ nextState L f := fun v hv => by
      rw [Category.assoc, baseProj_base, ← Category.assoc, hv, Category.assoc, Category.assoc,
        stepLift_next]
    have e₁ := stepContinue_baseChange h E p v hv (k₁ v hv)
    have e₂ := stepContinue_baseChange h E p v' hv' (k₁ v' hv')
    rw [← ha, Category.assoc e, hab, ← Category.assoc e, hb, e₂] at e₁
    exact baseChange_hom_ext r (stepContinue_inj e₁).2.symm (hv.trans hv'.symm)⟩

/-- Every element of `r*(Ψ_f E)` comes from `Ψ_k(r*E)`. -/
theorem stepBaseChangeHom_cover : haveI := mono_stepBaseChangeHom (𝒩 := 𝒩) h E
    (Subobject.mk (stepBaseChangeHom h E).arrow).Factors
      (𝟙 (baseChange r (stepDiagram L 𝒩 f E)).total) := by
  have := mono_stepBaseChangeHom (𝒩 := 𝒩) h E
  have hz : ∀ {S : C} (e : S ⟶ (baseChange r (stepDiagram L 𝒩 f E)).total),
      (e ≫ baseProj r _) ≫ (stepDiagram L 𝒩 f E).base =
        (e ≫ (baseChange r (stepDiagram L 𝒩 f E)).base) ≫ r := fun e => by
    rw [Category.assoc, baseProj_base, Category.assoc]
  refine stepDiagram_cases (baseProj r (stepDiagram L 𝒩 f E)) (fun S e n q hq => ?_)
    (fun S e q v hv hq => ?_)
  · have hb := hz e
    rw [hq, stepReturn_base] at hb
    have hr := (exitValue_returns L f).comp q
    rw [hb, returns_uniform hD h] at hr
    have hd := (factors_exitDomain L k _).mpr ⟨_, hr⟩
    refine (Subobject.mk_factors_iff _ _).mpr
      ⟨stepReturn (baseChange r E) n ((exitDomain L k).factorThru _ hd), ?_⟩
    change stepReturn (baseChange r E) n ((exitDomain L k).factorThru _ hd) ≫
      (stepBaseChangeHom h E).arrow = e ≫ 𝟙 _
    rw [Category.comp_id]
    refine baseChange_hom_ext r ?_ ?_
    · rw [stepReturn_baseChange, hq]
      refine congrArg (stepReturn E n) ((cancel_mono (exitDomain L f).arrow).mp ?_)
      rw [Category.assoc, exitLift_arrow, ← Category.assoc, Subobject.factorThru_arrow, hb]
    · rw [base_comp, stepReturn_base, Subobject.factorThru_arrow]
  · have hb := hz e
    rw [hq, stepContinue_base] at hb
    have hc := (nextState_continues L f).comp q
    rw [hb, continues_uniform hD h] at hc
    obtain ⟨z', hz', hr⟩ := hc
    have hd := (factors_stepDomain L k _).mpr ⟨z', hz'⟩
    have hn : (stepDomain L k).factorThru _ hd ≫ nextState L k = z' := by
      rw [comp_nextState, Subobject.factorThru_arrow]
      exact hz'
    have hp : (stepDomain L k).factorThru _ hd ≫ stepLift h = q := by
      rw [← cancel_mono (stepDomain L f).arrow, Category.assoc, stepLift_arrow, ← Category.assoc,
        Subobject.factorThru_arrow, hb]
    have hv' : baseLift r v z' (hv.trans hr.symm) ≫ (baseChange r E).base =
        (stepDomain L k).factorThru _ hd ≫ nextState L k := by rw [baseLift_base, hn]
    refine (Subobject.mk_factors_iff _ _).mpr ⟨stepContinue _ _ hv', ?_⟩
    change stepContinue _ _ hv' ≫ (stepBaseChangeHom h E).arrow = e ≫ 𝟙 _
    rw [Category.comp_id]
    refine baseChange_hom_ext r ?_ ?_
    · rw [stepContinue_baseChange h E _ _ hv' (by rw [baseLift_proj, hv, hp]), hq]
      exact stepContinue_congr hp (baseLift_proj _ _ _ _)
    · rw [base_comp, stepContinue_base, Subobject.factorThru_arrow]

/-- **The step functor is stable under substitution**: `Ψ_k(r*E) ≅ r*(Ψ_f E)`. -/
def stepBaseChange : stepDiagram L 𝒩 k (baseChange r E) ≅ baseChange r (stepDiagram L 𝒩 f E) :=
  haveI := mono_stepBaseChangeHom (𝒩 := 𝒩) h E
  isoOfMono (stepBaseChangeHom h E) (stepBaseChangeHom_cover h E)

variable (𝒩) in
/-- The comparison `r*(▷_X Ψ_f(Run f)) ≅ ▷_Z Ψ_k(Run k)`: substitution commutes with `▷` and with
the step functor. -/
def fixedBaseChange : baseChange r (later ρ (stepDiagram L 𝒩 f (Run L 𝒩 f))) ≅
    later ρ (stepDiagram L 𝒩 k (Run L 𝒩 k)) :=
  (laterBaseChange ρ r (stepDiagram L 𝒩 f (Run L 𝒩 f))).symm ≪≫
    (laterFunctor ρ Z 𝒩).mapIso ((stepBaseChange h (Run L 𝒩 f)).symm ≪≫
      (stepFunctor L 𝒩 k).mapIso (runBaseChange hD h))

/-- **Proposition 34.22: the fixed-object isomorphism is natural in substitution.** -/
theorem runFixed_natural :
    baseChangeMap r (runFixed L 𝒩 f).hom ≫ (fixedBaseChange 𝒩 h).hom =
      (runBaseChange hD h).hom ≫ (runFixed L 𝒩 k).hom :=
  (later_run_hasExtent L 𝒩 k).hom_unique _ _

end Step

/-! ### Substitution of a parameter -/

section Parameter

variable (𝒩) (u : Δ ⟶ Γ) (g : Γ ⊗ X ⟶ (L (Y ⨿ X)).obj)

/-- **Proposition 34.22: parameter substitution.** For `g : Γ × X → L_Σ(Y + X)` and `u : Δ → Γ`, the
running process of `g` pulls back along `u × X` to the running process of `g (u × X)`. -/
def runParameter : baseChange (u ▷ X) (Run L 𝒩 (parametrized hD g)) ≅
    Run L 𝒩 (parametrized hD (u ▷ X ≫ g)) :=
  runBaseChange hD (parametrized_substitute hD u g)

/-- The isomorphism `Run(g) ≅ ▷ Ψ_g(Run(g))` is natural in the parameter. -/
theorem runParameter_natural : baseChangeMap (u ▷ X) (runFixed L 𝒩 (parametrized hD g)).hom ≫
      (fixedBaseChange 𝒩 (parametrized_substitute hD u g)).hom =
    (runParameter 𝒩 hD u g).hom ≫ (runFixed L 𝒩 (parametrized hD (u ▷ X ≫ g))).hom :=
  runFixed_natural (parametrized_substitute hD u g)

end Parameter

end Substitution

end FiniteReturns

end EffectiveDomainTheory
