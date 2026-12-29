import EffectiveDomainTheory.PartialFunctions.Guarded.ReturnTags
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedSlices
import EffectiveDomainTheory.PartialFunctions.Guarded.RunningStages
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials
import EffectiveDomainTheory.PartialFunctions.Guarded.LaterProducts

/-!
# The return observation of a running process (§34.7)

Let `G = Run(f)`, seen as a diagram over `1`, let `M` be the diagram underlying `Ψ_f(G)`, and let
`e : G → ▷M` be the unfolding followed by the projection from the slice pullback. The return
observation `o_f : G → Q(Y)` is found by guarded recursion in the function object `H = Q^G`.

* `FiniteReturns.runUnfolding`: `e : G → ▷M`.
* `FiniteReturns.tagStep`: `b : H × M → ΔY + Q`, with `b(u, ι₁ p) = ι₁ v(p)` and
  `b(u, ι₂ (p, g)) = ι₂ u(g)`.
* `FiniteReturns.observationStep`: `k : ▷H → H`, the curried composite
  `▷H × G → ▷H × ▷M ≅ ▷(H × M) → ▷(ΔY + Q) ≅ Q`.
* **`FiniteReturns.returnObservation`**: `o_f : G → Q(Y)`, the transpose of `k♯ : 1 → H`.
* **`FiniteReturns.returnObservation_unfold`**: `o_f = θ ∘ ▷(v + o_f) ∘ e`, and it is the only such
  morphism (`FiniteReturns.returnObservation_unique`).
* `FiniteReturns.returnObservation_zero`, `FiniteReturns.returnObservation_return`,
  `FiniteReturns.returnObservation_continue`: it is `*` at stage zero; at a successor a return
  supplies `(0, v(p))`, and a continuation applies `o_f` to the tail, incrementing any tag.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable [HasFiniteCoproducts C] {S T X Y Γ : C}

namespace InverseDiagram

/-! ## Two general morphisms -/

section Forget

variable {𝒩 : NumeralObject C} {A B : InverseDiagram 𝒩 X} {D : InverseDiagram 𝒩 (𝟙_ C)}

/-- The morphism of underlying diagrams. -/
def forgetMap (φ : A ⟶ B) : forgetBase A ⟶ forgetBase B where
  arrow := φ.arrow
  stage := φ.stage
  base := toUnit_unique _ _
  natural := φ.natural

variable (ρ) in
/-- A morphism out of the diagram underlying a coproduct over `X`. -/
def forgetDesc (g₁ : forgetBase A ⟶ D) (g₂ : forgetBase B ⟶ D) :
    forgetBase (sum ρ A B) ⟶ D where
  arrow := (coprod.desc g₁.arrow g₂.arrow : A.total ⨿ B.total ⟶ D.total)
  stage := by
    change coprod.desc g₁.arrow g₂.arrow ≫ D.stage = coprod.desc A.stage B.stage
    rw [coprod.desc_comp, g₁.stage, g₂.stage]
    rfl
  base := toUnit_unique _ _
  natural T w w' m h := by
    have hr := (sum_res ρ w m w').mp h
    have hs : (w' ≫ (coprod.desc g₁.arrow g₂.arrow : A.total ⨿ B.total ⟶ D.total)) ≫
        D.stage = m := by
      rw [Category.assoc, coprod.desc_comp, g₁.stage, g₂.stage]
      exact h.stage
    rw [← hs, ← factors_resLocus]
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a', hr', e'⟩ := hr.1 e a ha
      rw [comp_lift, factors_resLocus, Category.assoc e, hs, ← Category.assoc, ← Category.assoc,
        ha, e', Category.assoc, Category.assoc, coprod.inl_desc]
      exact g₁.natural hr'
    · obtain ⟨a', hr', e'⟩ := hr.2 e a ha
      rw [comp_lift, factors_resLocus, Category.assoc e, hs, ← Category.assoc, ← Category.assoc,
        ha, e', Category.assoc, Category.assoc, coprod.inr_desc]
      exact g₂.natural hr'

theorem forgetDesc_inl (g₁ : forgetBase A ⟶ D) (g₂ : forgetBase B ⟶ D) (a : T ⟶ A.total) :
    (a ≫ (sumInl ρ A B).arrow) ≫ (forgetDesc ρ g₁ g₂).arrow = a ≫ g₁.arrow := by
  rw [Category.assoc]
  exact congrArg (a ≫ ·) (coprod.inl_desc _ _)

theorem forgetDesc_inr (g₁ : forgetBase A ⟶ D) (g₂ : forgetBase B ⟶ D) (b : T ⟶ B.total) :
    (b ≫ (sumInr ρ A B).arrow) ≫ (forgetDesc ρ g₁ g₂).arrow = b ≫ g₂.arrow := by
  rw [Category.assoc]
  exact congrArg (b ≫ ·) (coprod.inr_desc _ _)

theorem sumInl_sumMap {A' B' : InverseDiagram 𝒩 X} (f : A ⟶ A') (g : B ⟶ B') :
    (sumInl ρ A B).arrow ≫ (sumMap ρ f g).arrow = f.arrow ≫ (sumInl ρ A' B').arrow :=
  (congrArg Hom.arrow (sumInl_desc ρ (f ≫ sumInl ρ A' B') (g ≫ sumInr ρ A' B')) : _)

theorem sumInr_sumMap {A' B' : InverseDiagram 𝒩 X} (f : A ⟶ A') (g : B ⟶ B') :
    (sumInr ρ A B).arrow ≫ (sumMap ρ f g).arrow = g.arrow ≫ (sumInr ρ A' B').arrow :=
  (congrArg Hom.arrow (sumInr_desc ρ (f ≫ sumInl ρ A' B') (g ≫ sumInr ρ A' B')) : _)

end Forget

section Distribute

variable {𝒩 : NumeralObject C} {H A B D : InverseDiagram 𝒩 X}

variable (ρ) in
/-- A morphism out of `H × (A + B)` from its two components. -/
def distribDesc (g₁ : H ⊗ A ⟶ D) (g₂ : H ⊗ B ⟶ D) : H ⊗ sum ρ A B ⟶ D :=
  (H ◁ sumDesc ρ (curry ρ g₁) (curry ρ g₂)) ≫ ev ρ H D

theorem whiskerLeft_inl_distribDesc (g₁ : H ⊗ A ⟶ D) (g₂ : H ⊗ B ⟶ D) :
    (H ◁ sumInl ρ A B) ≫ distribDesc ρ g₁ g₂ = g₁ := by
  rw [distribDesc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, sumInl_desc, curry_ev]

theorem whiskerLeft_inr_distribDesc (g₁ : H ⊗ A ⟶ D) (g₂ : H ⊗ B ⟶ D) :
    (H ◁ sumInr ρ A B) ≫ distribDesc ρ g₁ g₂ = g₂ := by
  rw [distribDesc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, sumInr_desc, curry_ev]

/-- Evaluation of `distribDesc` at a fixed element of `H`. -/
theorem lift_distribDesc (g₁ : H ⊗ A ⟶ D) (g₂ : H ⊗ B ⟶ D) (h : 𝟙_ (InverseDiagram 𝒩 X) ⟶ H) :
    lift (toUnit _ ≫ h) (𝟙 (sum ρ A B)) ≫ distribDesc ρ g₁ g₂ =
      sumDesc ρ (lift (toUnit _ ≫ h) (𝟙 A) ≫ g₁) (lift (toUnit _ ≫ h) (𝟙 B) ≫ g₂) := by
  refine sum_hom_ext ρ ?_ ?_
  · rw [sumInl_desc]
    conv_rhs => rw [← whiskerLeft_inl_distribDesc (ρ := ρ) g₁ g₂]
    rw [← Category.assoc, ← Category.assoc, comp_lift, lift_whiskerLeft, ← Category.assoc,
      comp_toUnit, Category.comp_id, Category.id_comp]
  · rw [sumInr_desc]
    conv_rhs => rw [← whiskerLeft_inr_distribDesc (ρ := ρ) g₁ g₂]
    rw [← Category.assoc, ← Category.assoc, comp_lift, lift_whiskerLeft, ← Category.assoc,
      comp_toUnit, Category.comp_id, Category.id_comp]

end Distribute

end InverseDiagram

namespace FiniteReturns

open InverseDiagram

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (𝒩 : NumeralObject C) (f : X ⟶ (L (Y ⨿ X)).obj)

/-! ## The unfolding -/

/-- `G`: the diagram over `1` underlying `Run(f)`. -/
abbrev runBase : InverseDiagram 𝒩 (𝟙_ C) := forgetBase (Run L 𝒩 f)

/-- The diagram over `1` underlying `Ψ_f(E)`. For `E = Run(f)` this is `M`. -/
abbrev stepBase (E : InverseDiagram 𝒩 X) : InverseDiagram 𝒩 (𝟙_ C) :=
  forgetBase (stepDiagram L 𝒩 f E)

/-- **`e : G → ▷M`**, the unfolding of `Run(f)` followed by the projection from the slice
pullback `▷_X M`. -/
def runUnfolding : runBase L 𝒩 f ⟶ later ρ (stepBase L 𝒩 f (Run L 𝒩 f)) :=
  forgetMap (runFixed L 𝒩 f).hom ≫ laterForget ρ (stepDiagram L 𝒩 f (Run L 𝒩 f))

/-! ## One step of the observation -/

/-- The returned values, as a morphism from the return summand to `ΔY`. -/
def returnValues : forgetBase (constant 𝒩 (exitDomain L f).arrow) ⟶ const (𝟙_ C) 𝒩 Y :=
  toConst (forgetBase (constant 𝒩 (exitDomain L f).arrow))
    ((snd _ _ : 𝒩.N ⊗ (exitDomain L f : C) ⟶ _) ≫ exitValue L f) fun T a b m h => by
      have k := ((constant_res (exitDomain L f).arrow a m b).mp h).2
      have k' : b ≫ (snd _ _ : 𝒩.N ⊗ (exitDomain L f : C) ⟶ _) = a ≫ snd _ _ := by
        rw [k, lift_snd]
      rw [← Category.assoc, ← Category.assoc, k']

/-- The tails, as a morphism from the continuation summand of `Ψ_f(E)` to `E`. -/
def continueTail (E : InverseDiagram 𝒩 X) :
    forgetBase (dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E)) ⟶
      forgetBase E where
  arrow := (baseProj (nextState L f) E : (baseChange (nextState L f) E).total ⟶ E.total)
  stage := baseProj_stage (nextState L f) (A := E)
  base := toUnit_unique _ _
  natural _ _ _ _ h := baseProj_res _ h

/-- `v + π : M → ΔY + G` reads the output of a return and the tail of a continuation. -/
def stepRead (E : InverseDiagram 𝒩 X) :
    stepBase L 𝒩 f E ⟶ sum ρ (const (𝟙_ C) 𝒩 Y) (forgetBase E) :=
  forgetDesc ρ (returnValues L 𝒩 f ≫ sumInl ρ _ _) (continueTail L 𝒩 f E ≫ sumInr ρ _ _)

/-- `H = Q(Y)^G`. -/
abbrev Observations : InverseDiagram 𝒩 (𝟙_ C) :=
  expo ρ (runBase L 𝒩 f) (returnTags ρ (𝟙_ C) 𝒩 Y)

/-- **`b : H × M → ΔY + Q`**, with `b(u, ι₁ p) = ι₁ v(p)` and `b(u, ι₂ (p, g)) = ι₂ u(g)`. -/
def tagStep : Observations L 𝒩 f ⊗ stepBase L 𝒩 f (Run L 𝒩 f) ⟶
    sum ρ (const (𝟙_ C) 𝒩 Y) (returnTags ρ (𝟙_ C) 𝒩 Y) :=
  (Observations L 𝒩 f ◁ stepRead L 𝒩 f (Run L 𝒩 f)) ≫
    distribDesc ρ (snd _ _ ≫ sumInl ρ _ _)
      (lift (snd _ _) (fst _ _) ≫ ev ρ (runBase L 𝒩 f) (returnTags ρ (𝟙_ C) 𝒩 Y) ≫ sumInr ρ _ _)

/-- The composite `G × ▷H → ▷H × ▷M ≅ ▷(H × M) → ▷(ΔY + Q) ≅ Q`. -/
def observationBody : runBase L 𝒩 f ⊗ later ρ (Observations L 𝒩 f) ⟶
    returnTags ρ (𝟙_ C) 𝒩 Y :=
  lift (snd _ _) (fst _ _ ≫ runUnfolding L 𝒩 f) ≫
    (laterProductIso ρ (Observations L 𝒩 f) (stepBase L 𝒩 f (Run L 𝒩 f))).inv ≫
      laterMap ρ (tagStep L 𝒩 f) ≫ (theta ρ (𝟙_ C) 𝒩 Y).hom

/-- **`k : ▷H → H`**, the curried composite. -/
def observationStep : later ρ (Observations L 𝒩 f) ⟶ Observations L 𝒩 f :=
  curry ρ (observationBody L 𝒩 f)

/-- `k♯ : 1 → H`. -/
def observationName : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f :=
  sharp ρ (snd _ _ ≫ observationStep L 𝒩 f)

/-- **The return observation** `o_f : G → Q(Y)`, the transpose of `k♯`. -/
def returnObservation : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y :=
  lift (𝟙 _) (toUnit _ ≫ observationName L 𝒩 f) ≫ ev ρ _ _

/-! ## Its unfolding -/

/-- One step of an observation `o`: `▷(v + o)` after the unfolding, followed by `θ`. -/
def unfoldObservation (o : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y) :
    runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y :=
  runUnfolding L 𝒩 f ≫ laterMap ρ (stepRead L 𝒩 f (Run L 𝒩 f) ≫ sumMap ρ (𝟙 _) o) ≫
    (theta ρ (𝟙_ C) 𝒩 Y).hom

/-- The transpose of a global element of `H`. -/
def ofName (h : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f) :
    runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y := lift (𝟙 _) (toUnit _ ≫ h) ≫ ev ρ _ _

theorem lift_tagStep (h : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f) :
    lift (toUnit _ ≫ h) (𝟙 _) ≫ tagStep L 𝒩 f =
      stepRead L 𝒩 f (Run L 𝒩 f) ≫ sumMap ρ (𝟙 _) (ofName L 𝒩 f h) := by
  have e : lift (toUnit _ ≫ h) (𝟙 (stepBase L 𝒩 f (Run L 𝒩 f))) ≫
      (Observations L 𝒩 f ◁ stepRead L 𝒩 f (Run L 𝒩 f)) =
        stepRead L 𝒩 f (Run L 𝒩 f) ≫ lift (toUnit _ ≫ h) (𝟙 _) := by
    rw [lift_whiskerLeft, comp_lift, ← Category.assoc, comp_toUnit, Category.id_comp,
      Category.comp_id]
  rw [tagStep, ← Category.assoc, e, Category.assoc, lift_distribDesc]
  congr 1
  rw [sumMap]
  congr 1
  · rw [lift_snd_assoc]
  · rw [← Category.assoc, ← Category.assoc, comp_lift, lift_snd, lift_fst, ofName]

/-- `(▷h, e) = e ≫ ▷(h, 1)` for a global element `h`. -/
theorem lift_next_runUnfolding (h : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f) :
    lift (toUnit _ ≫ h ≫ next ρ _) (runUnfolding L 𝒩 f) ≫
        (laterProductIso ρ (Observations L 𝒩 f) (stepBase L 𝒩 f (Run L 𝒩 f))).inv =
      runUnfolding L 𝒩 f ≫ laterMap ρ (lift (toUnit _ ≫ h) (𝟙 _)) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have hc : laterMap ρ (lift (toUnit _ ≫ h) (𝟙 (stepBase L 𝒩 f (Run L 𝒩 f)))) ≫
      (laterProductIso ρ (Observations L 𝒩 f) (stepBase L 𝒩 f (Run L 𝒩 f))).hom =
        lift (laterMap ρ (toUnit _ ≫ h)) (𝟙 _) := by
    change (laterFunctor ρ (𝟙_ C) 𝒩).map _ ≫ laterComparison (laterFunctor ρ (𝟙_ C) 𝒩) _ _ = _
    rw [laterComparison, comp_lift, ← Functor.map_comp, ← Functor.map_comp, lift_fst, lift_snd,
      CategoryTheory.Functor.map_id]
    rfl
  rw [hc, comp_lift, Category.comp_id]
  congr 1
  have ht : IsTerminal (later ρ (𝟙_ (InverseDiagram 𝒩 (𝟙_ C)))) := 
    IsTerminal.ofIso isTerminalTensorUnit (laterTopIso ρ (𝟙_ C) 𝒩).symm
  have hm : laterMap ρ (toUnit (stepBase L 𝒩 f (Run L 𝒩 f)) ≫ h) =
      laterMap ρ (toUnit _) ≫ laterMap ρ h := (laterFunctor ρ (𝟙_ C) 𝒩).map_comp _ _
  rw [next_natural, hm, ← Category.assoc, ← Category.assoc]
  congr 1
  exact ht.hom_ext _ _

theorem ofName_step (h : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f) :
    ofName L 𝒩 f (h ≫ next ρ _ ≫ observationStep L 𝒩 f) =
      unfoldObservation L 𝒩 f (ofName L 𝒩 f h) := by
  have e : lift (𝟙 (runBase L 𝒩 f)) (toUnit _ ≫ h ≫ next ρ _ ≫ observationStep L 𝒩 f) =
      lift (𝟙 _) (toUnit _ ≫ h ≫ next ρ _) ≫ (runBase L 𝒩 f ◁ observationStep L 𝒩 f) := by
    rw [lift_whiskerLeft]
    simp only [Category.assoc]
  rw [ofName, e, Category.assoc, observationStep, curry_ev, observationBody, ← Category.assoc,
    comp_lift, lift_snd, lift_fst_assoc, Category.id_comp, ← Category.assoc, lift_next_runUnfolding,
    unfoldObservation, ← lift_tagStep, Category.assoc, ← Category.assoc (laterMap ρ _)]
  congr 2
  exact ((laterFunctor ρ (𝟙_ C) 𝒩).map_comp _ _).symm

/-- **`o_f = θ ∘ ▷(v + o_f) ∘ e`.** -/
theorem returnObservation_unfold :
    returnObservation L 𝒩 f = unfoldObservation L 𝒩 f (returnObservation L 𝒩 f) := by
  have h : observationName L 𝒩 f ≫ next ρ _ ≫ observationStep L 𝒩 f = observationName L 𝒩 f := by
    have k := sharp_equation ρ (snd (𝟙_ (InverseDiagram 𝒩 (𝟙_ C))) _ ≫ observationStep L 𝒩 f)
    rwa [lift_snd_assoc, Category.assoc] at k
  have k := ofName_step L 𝒩 f (observationName L 𝒩 f)
  rw [h] at k
  exact k

/-- The name of an observation, as a global element of `H`. -/
def nameOf (o : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y) :
    𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f := curry ρ (fst _ _ ≫ o)

theorem ofName_nameOf (o : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y) :
    ofName L 𝒩 f (nameOf L 𝒩 f o) = o := by
  have e : lift (𝟙 (runBase L 𝒩 f)) (toUnit _ ≫ nameOf L 𝒩 f o) =
      lift (𝟙 _) (toUnit _) ≫ (runBase L 𝒩 f ◁ nameOf L 𝒩 f o) := by rw [lift_whiskerLeft]
  rw [ofName, e, Category.assoc, nameOf, curry_ev, lift_fst_assoc, Category.id_comp]

theorem ofName_injective {h h' : 𝟙_ (InverseDiagram 𝒩 (𝟙_ C)) ⟶ Observations L 𝒩 f}
    (e : ofName L 𝒩 f h = ofName L 𝒩 f h') : h = h' := by
  have k : ∀ h, h = nameOf L 𝒩 f (ofName L 𝒩 f h) := fun h => eq_curry ρ (by
    have e' : runBase L 𝒩 f ◁ h = fst _ _ ≫ lift (𝟙 _) (toUnit _ ≫ h) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, lift_fst]
      · rw [whiskerLeft_snd, lift_snd]
        congr 1
        exact toUnit_unique _ _
    rw [e', Category.assoc]
    rfl)
  rw [k h, k h', e]

/-- **The return observation is the only solution of its unfolding.** -/
theorem returnObservation_unique {o : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y}
    (h : o = unfoldObservation L 𝒩 f o) : o = returnObservation L 𝒩 f := by
  have k : nameOf L 𝒩 f o ≫ next ρ _ ≫ observationStep L 𝒩 f = nameOf L 𝒩 f o := by
    refine ofName_injective L 𝒩 f ?_
    rw [ofName_step, ofName_nameOf, ← h]
  have e : nameOf L 𝒩 f o = observationName L 𝒩 f := eq_sharp (by
    rw [lift_snd_assoc, Category.assoc, k])
  rw [← ofName_nameOf L 𝒩 f o, e]
  rfl

/-! ## Its values -/

variable {L 𝒩 f}

/-- **`*` at stage zero.** -/
theorem returnObservation_zero {w : T ⟶ (Run L 𝒩 f).total}
    (h : w ≫ (Run L 𝒩 f).stage = 𝒩.zeroAt T) :
    IsPending (w ≫ (returnObservation L 𝒩 f).arrow) :=
  isPending_zero (by rw [Category.assoc, Hom.stage]; exact h)

theorem unfoldObservation_apply (o : runBase L 𝒩 f ⟶ returnTags ρ (𝟙_ C) 𝒩 Y)
    {w : T ⟶ (Run L 𝒩 f).total} {a : T ⟶ (stepDiagram L 𝒩 f (Run L 𝒩 f)).total}
    (h : w ≫ (runFixed L 𝒩 f).hom.arrow = a ≫ laterSucc ρ _) :
    w ≫ (unfoldObservation L 𝒩 f o).arrow =
      ((a ≫ (stepRead L 𝒩 f (Run L 𝒩 f)).arrow ≫ (sumMap ρ (𝟙 _) o).arrow) ≫ laterSucc ρ _) ≫
        thetaArrow ρ (𝟙_ C) 𝒩 Y := by
  have e₁ : w ≫ (runUnfolding L 𝒩 f).arrow = a ≫ laterSucc ρ (stepBase L 𝒩 f (Run L 𝒩 f)) := by
    change w ≫ (runFixed L 𝒩 f).hom.arrow ≫ laterForgetArrow ρ _ = _
    rw [← Category.assoc, h, Category.assoc, laterSucc_forget]
  change w ≫ (runUnfolding L 𝒩 f).arrow ≫ (laterMap ρ _).arrow ≫ thetaArrow ρ (𝟙_ C) 𝒩 Y = _
  rw [← Category.assoc, e₁, Category.assoc, laterSucc_map_assoc]
  rw [comp_arrow]
  simp only [Category.assoc]

theorem stepRead_return (n : T ⟶ 𝒩.N) (p : T ⟶ (exitDomain L f : C)) (E : InverseDiagram 𝒩 X) :
    stepReturn E n p ≫ (stepRead L 𝒩 f E).arrow =
      constElement n (toUnit T) (p ≫ exitValue L f) ≫
        (sumInl ρ (const (𝟙_ C) 𝒩 Y) (forgetBase E)).arrow := by
  refine (forgetDesc_inl (A := constant 𝒩 (exitDomain L f).arrow) _ _ _).trans ?_
  change (lift n p : T ⟶ 𝒩.N ⊗ (exitDomain L f : C)) ≫ (returnValues L 𝒩 f).arrow ≫ _ = _
  rw [← Category.assoc]
  refine congrArg (· ≫ (sumInl ρ (const (𝟙_ C) 𝒩 Y) (forgetBase E)).arrow) (const_ext ?_ ?_ ?_)
  · rw [Category.assoc, Hom.stage, constElement_stage]
    exact lift_fst _ _
  · exact toUnit_unique _ _
  · rw [constElement_val, Category.assoc]
    refine (congrArg (fun t => (lift n p : T ⟶ 𝒩.N ⊗ (exitDomain L f : C)) ≫ t)
      (toConst_val _ _)).trans ?_
    rw [← Category.assoc, lift_snd]

theorem stepRead_continue (E : InverseDiagram 𝒩 X) (p : T ⟶ (stepDomain L f : C))
    (v : T ⟶ E.total) (h : v ≫ E.base = p ≫ nextState L f) :
    stepContinue p v h ≫ (stepRead L 𝒩 f E).arrow =
      v ≫ (sumInr ρ (const (𝟙_ C) 𝒩 Y) (forgetBase E)).arrow := by
  refine (forgetDesc_inr (ρ := ρ) (A := constant 𝒩 (exitDomain L f).arrow)
    (B := dependentSum (stepDomain L f).arrow (baseChange (nextState L f) E))
    (returnValues L 𝒩 f ≫ sumInl ρ _ _) (continueTail L 𝒩 f E ≫ sumInr ρ _ _)
    (baseLift (nextState L f) v p h)).trans ?_
  change baseLift (nextState L f) v p h ≫ baseProj (nextState L f) E ≫ _ = _
  rw [← Category.assoc, baseLift_proj]

/-- **At a successor a return supplies `(0, v(p))`.** -/
theorem returnObservation_return {w : T ⟶ (Run L 𝒩 f).total} {n : T ⟶ 𝒩.N}
    {p : T ⟶ (exitDomain L f : C)}
    (h : w ≫ (runFixed L 𝒩 f).hom.arrow = stepReturn (Run L 𝒩 f) n p ≫ laterSucc ρ _) :
    HasTag (w ≫ (returnObservation L 𝒩 f).arrow) (𝒩.zeroAt T) (p ≫ exitValue L f) := by
  rw [returnObservation_unfold, unfoldObservation_apply _ h, ← Category.assoc (stepReturn _ _ _),
    stepRead_return, Category.assoc _ _ (sumMap ρ _ _).arrow]
  have e : (sumInl ρ (const (𝟙_ C) 𝒩 Y) (runBase L 𝒩 f)).arrow ≫
      (sumMap ρ (𝟙 _) (returnObservation L 𝒩 f)).arrow = (sumInl ρ _ _).arrow := by
    rw [sumInl_sumMap, id_arrow, Category.id_comp]
  rw [e]
  have k := hasTag_nextReturn (ρ := ρ) (constElement (𝒩 := 𝒩) n (toUnit T) (p ≫ exitValue L f))
  rw [constElement_val] at k
  simpa only [nextReturn, Category.assoc] using k

/-- **A continuation applies `o_f` to the tail, incrementing any tag.** -/
theorem returnObservation_continue {w v : T ⟶ (Run L 𝒩 f).total} {p : T ⟶ (stepDomain L f : C)}
    {hv : v ≫ (Run L 𝒩 f).base = p ≫ nextState L f}
    (h : w ≫ (runFixed L 𝒩 f).hom.arrow = stepContinue p v hv ≫ laterSucc ρ _)
    (k : T ⟶ 𝒩.N) (y : T ⟶ Y) : HasTag (w ≫ (returnObservation L 𝒩 f).arrow) k y ↔
      ∃ j, k = j ≫ 𝒩.succ ∧ HasTag (v ≫ (returnObservation L 𝒩 f).arrow) j y := by
  conv_lhs => rw [returnObservation_unfold]
  rw [unfoldObservation_apply _ h, ← Category.assoc (stepContinue _ _ _), stepRead_continue,
    Category.assoc _ _ (sumMap ρ _ _).arrow]
  have e : (sumInr ρ (const (𝟙_ C) 𝒩 Y) (runBase L 𝒩 f)).arrow ≫
      (sumMap ρ (𝟙 _) (returnObservation L 𝒩 f)).arrow =
        (returnObservation L 𝒩 f).arrow ≫ (sumInr ρ _ _).arrow := sumInr_sumMap _ _
  rw [e, ← hasTag_nextTags (ρ := ρ)]
  simp only [nextTags, Category.assoc]

end FiniteReturns

end EffectiveDomainTheory
