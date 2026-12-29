import EffectiveDomainTheory.PartialFunctions.Guarded.SemanticDomains
import EffectiveDomainTheory.PartialFunctions.Guarded.LaterProducts

/-!
# Comparison with the cartesian trace (§36.5, Proposition 36.13)

Let `X`, `Y` and `D` be computation objects with generating posets, `F : X × D → D` and
`G : X × D → Y` ambient maps, `A` and `B` causal realizations of `F` and `G`, and `λ` a value delay.

* `InverseDiagram.guardedOutput`: `T = Tr_g^{Hist D}(t)` for `t = ⟨B, A⟩(id × λ)`, with
  `InverseDiagram.guardedOutput_eq`: `T(x) = B(x, L(y(x)))`.
* `InverseDiagram.guardedOutput_realizes`: `s_Y(T(x)) = G(a, F†(a))` at `a = s_X(x)`.
* `ComputationBasis.semanticTrace`: `H(x) = Ĝ(x, F̂†(x))` on `X^all`, for the stage-zero extensions
  of `F` and `G`. **The iterates at `j_X a` are the images of those at `a`**
  (`ComputationBasis.iterates_pairExtension`), so `F̂†` extends `F†`
  (`ComputationBasis.stageExtension_solution`).
* `ComputationBasis.ExtendsPair`: an effective map `h : X^all × D^all → Y^all × D^all` which
  restricts to `⟨G, F⟩`. There is exactly one (`ComputationBasis.existsUnique_extendsPair`), and
  **its cartesian trace (34.2) in `C⊥` is `H`** (`ComputationBasis.trace_apply`).
* `ComputationBasis.trace_comparison`: **Proposition 36.13**. The two squares
  `Φ(Hist j_Y) Φ(T) = Φ(T̂) Φ(Hist j_X)` and `s_{Y'} Φ(T̂) = H s_{X'}` commute.
* `ComputationBasis.trace_comparison_history`: the case `A = Hist F` and `λ = σ_D`.
* `ComputationBasis.timedExtension_guardedOutput_realizes`: the right-hand square with parameters.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor
open NumeralObject InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Z Γ : C} {𝒩 : NumeralObject C} {X Y D : OmegaCat ρ} [HasFiniteCoproducts C]

/-! ## The guarded trace -/

namespace InverseDiagram

variable (l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D)
variable (A : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D)
variable (B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y)

/-- **`T = Tr_g^{Hist D}(t)`** for `t = ⟨B, A⟩(id × λ)`. -/
def guardedOutput : Causal Z 𝒩 X Y :=
  (guardedTrace ρ Z 𝒩).trace (historyDiagram Z 𝒩 D) (historyDiagram Z 𝒩 X ◁ l ≫ lift B A)

/-- **`T(x) = B(x, L(y(x)))`** for the solution `y(x) = A(x, L(y(x)))`. -/
theorem guardedOutput_eq :
    guardedOutput l A B = lift (𝟙 _) (feedback l A ≫ delayOf l) ≫ B :=
  (guardedFixedPoints ρ Z 𝒩).traceMap_eq (u := feedback l A) (by
    have h : lift (𝟙 (historyDiagram Z 𝒩 X)) (feedback l A ≫ next ρ (historyDiagram Z 𝒩 D)) ≫
        historyDiagram Z 𝒩 X ◁ l = lift (𝟙 _) (feedback l A ≫ delayOf l) := by
      rw [lift_whiskerLeft, Category.assoc]
      rfl
    refine ((Category.assoc ..).symm.trans (congrArg (· ≫ lift B A) h)).trans ?_
    rw [comp_lift, feedback_equation])

variable {l A B}
variable {sX : Complete Z 𝒩 X ⟶ X.carrier} {sD : Complete Z 𝒩 D ⟶ D.carrier}
variable {sY : Complete Z 𝒩 Y ⟶ Y.carrier}
variable {F : (X.product D).carrier ⊗ Z ⟶ D.carrier} {G : (X.product D).carrier ⊗ Z ⟶ Y.carrier}

/-- **`s_Y(T(x)) = G(a, F†(a))` at `a = s_X(x)`**: the guarded trace realizes `a ↦ G(a, F†(a))`, for
the supremum `F†` of the iterates. -/
theorem guardedOutput_realizes (hX : IsHistorySup sX) (hD : IsHistorySup sD)
    (sepX : X.IsSeparated) (sepD : D.IsSeparated) (hl : IsValueDelay l sD)
    (hA : RealizesPair sX sD sD A F) (hB : RealizesPair sX sD sY B G)
    {f : X.carrier ⊗ Z ⟶ D.carrier} (hf : 𝒩.IsChainSup D (iterates 𝒩 F (delayPoint l)) f) :
    Realizes sX sY (guardedOutput l A B) (applyAt G (fst X.carrier Z) f (snd _ _)) := by
  refine realizes_iff_at.mpr fun T φ => ?_
  have h₁ : guardedOutput l A B =
      feedbackInput l A ≫ (historyProductIso Z 𝒩 X D).hom ≫ B := by
    rw [guardedOutput_eq, feedbackInput, Category.assoc, Iso.inv_hom_id_assoc]
  have h₂ := realizes_iff_at.mp hB (φ ≫ onComplete (feedbackInput l A))
  have h₃ : (φ ≫ onComplete (feedbackInput l A)) ≫ productSup sX sD =
      lift (φ ≫ sX) (φ ≫ onComplete (feedback l A) ≫ sD) := by
    rw [Category.assoc, feedbackInput, comp_productSup_lift, ← Category.assoc, onComplete_id,
      onComplete_comp, Category.assoc]
    have k := realizes_iff_at.mp hl (φ ≫ onComplete (feedback l A))
    rw [lift_fst] at k
    simp only [Category.assoc] at k
    rw [k]
  have h₄ : φ ≫ onComplete (feedback l A) ≫ sD =
      lift (φ ≫ sX) (φ ≫ familiesBase ρ _) ≫ f :=
    (feedback_isChainSup hX hD sepX sepD hl hA φ).unique sepD (hf.substitute _)
  rw [h₁, onComplete_comp, comp_applyAt, lift_fst, lift_snd, ← h₄, applyAt, ← h₃]
  simp only [Category.assoc] at h₂ ⊢
  rw [h₂, ← Category.assoc φ (onComplete _) (familiesBase ρ _), onComplete_base]

end InverseDiagram

namespace ComputationBasis

variable (β : ComputationBasis σ 𝒩 X) (γ : ComputationBasis σ 𝒩 Y) (δ : ComputationBasis σ 𝒩 D)
variable (hM : ModelPrinciples ρ σ 𝒩)
variable (F : (X.product D).carrier ⊗ Z ⟶ D.carrier) (G : (X.product D).carrier ⊗ Z ⟶ Y.carrier)

omit [HasFiniteCoproducts C] in
/-- The least element of `D^all`. -/
theorem semanticLeast_le ⦃T : C⦄ (z : T ⟶ Z) (I : T ⟶ δ.all.carrier) :
    δ.all.relates (z ≫ toUnit Z ≫ δ.leastPoint ≫ δ.incl.arrow) I := by
  have e : z ≫ toUnit Z ≫ δ.leastPoint ≫ δ.incl.arrow =
      (toUnit T ≫ δ.least) ≫ (Ideal.yoneda δ.gens).arrow := by
    rw [leastPoint, Category.assoc, basic_incl_arrow, ← Category.assoc, ← Category.assoc,
      toUnit_unique (z ≫ toUnit Z) (toUnit T)]
  rw [e]
  exact (Ideal.yoneda_relates ..).mpr (δ.least_mem I)

/-- `F̂` is monotone. -/
theorem pairExtension_monotone ⦃T : C⦄ {I I' : T ⟶ β.all.carrier} {J J' : T ⟶ δ.all.carrier}
    (z : T ⟶ Z) (h : β.all.relates I I') (h' : δ.all.relates J J') :
    γ.all.relates (applyAt (β.pairExtension δ γ hM G) I J z)
      (applyAt (β.pairExtension δ γ hM G) I' J' z) := by
  rw [applyAt_pairExtension, applyAt_pairExtension]
  refine (β.prod δ).stageExtension_mono γ hM G ?_ z
  refine (Ideal.relates_iff ..).mpr fun S e p hp => ?_
  rw [← Category.assoc, comp_lift, mem_pairAll] at hp ⊢
  exact ⟨(Ideal.relates_iff ..).mp h e _ hp.1, (Ideal.relates_iff ..).mp h' e _ hp.2⟩

/-- **The least solution `F̂†(x) = ⋁_m F̂_x^m(⊥)` on the semantic completions.** -/
def semanticSolution : β.all.carrier ⊗ Z ⟶ δ.all.carrier :=
  dcpoSup (𝒩 := 𝒩) (D := Ideal.completionMonad.free.obj δ.gens) (iterates_increasing
    (F := β.pairExtension δ δ hM F) (d₀ := toUnit Z ≫ δ.leastPoint ≫ δ.incl.arrow)
    (fun _ _ _ _ _ z h h' => β.pairExtension_monotone δ δ hM F z h h')
    fun _ z I => δ.semanticLeast_le z I)

theorem semanticSolution_isChainSup : 𝒩.IsChainSup δ.all
    (iterates 𝒩 (β.pairExtension δ δ hM F) (toUnit Z ≫ δ.leastPoint ≫ δ.incl.arrow))
    (β.semanticSolution δ hM F) :=
  dcpoSup_isChainSup (𝒩 := 𝒩) (D := Ideal.completionMonad.free.obj δ.gens) _

/-- **The cartesian trace `H(x) = Ĝ(x, F̂†(x))`** of `⟨Ĝ, F̂⟩ : X^all × D^all → Y^all × D^all`, with
parameters in `Z`. -/
def semanticTrace : β.all.carrier ⊗ Z ⟶ γ.all.carrier :=
  applyAt (β.pairExtension δ γ hM G) (fst β.all.carrier Z) (β.semanticSolution δ hM F) (snd _ _)

/-- The iterates of `F`, as a map with the number of steps in the parameter. -/
private def stepwise : X.carrier ⊗ (𝒩.N ⊗ Z) ⟶ D.carrier :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
    iterates 𝒩 F (toUnit Z ≫ δ.leastPoint)

omit [HasFiniteCoproducts C] in
private theorem stepwise_app (x : T ⟶ X.carrier) (n : T ⟶ 𝒩.N) (z : T ⟶ Z) :
    lift x (lift n z) ≫ δ.stepwise F =
      lift n (lift x z) ≫ iterates 𝒩 F (toUnit Z ≫ δ.leastPoint) := by
  rw [stepwise, ← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_fst,
    lift_fst, lift_snd]

/-- **The iterates at `j_X a` are the images of those at `a`**: `F̂^m(⊥)` is the extension of
`F^m(⊥)`. -/
theorem iterates_pairExtension (n : T ⟶ 𝒩.N) (I : T ⟶ β.all.carrier) (z : T ⟶ Z) :
    lift n (lift I z) ≫ iterates 𝒩 (β.pairExtension δ δ hM F)
        (toUnit Z ≫ δ.leastPoint ≫ δ.incl.arrow) =
      lift I (lift n z) ≫ β.stageExtension δ hM (δ.stepwise F) := by
  let g : 𝒩.N ⊗ (β.all.carrier ⊗ Z) ⟶ δ.all.carrier :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
      β.stageExtension δ hM (δ.stepwise F)
  have hg : ∀ ⦃S : C⦄ (n : S ⟶ 𝒩.N) (I : S ⟶ β.all.carrier) (z : S ⟶ Z),
      lift n (lift I z) ≫ g = lift I (lift n z) ≫ β.stageExtension δ hM (δ.stepwise F) :=
    fun S n I z => by
      rw [← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_fst,
        lift_fst, lift_snd]
  rw [← hg]
  refine 𝒩.induction_eq (fun S p => ?_) (fun S n p h => ?_) n (lift I z)
  · obtain ⟨I, z, rfl⟩ : ∃ (I : S ⟶ β.all.carrier) (z : S ⟶ Z), p = lift I z :=
      ⟨p ≫ fst _ _, p ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [hg, iterates_zero]
    have k := β.stageExtension_const δ hM (toUnit Z ≫ δ.leastPoint) I z
    rw [Category.assoc] at k
    rw [← k]
    refine (β.stageExtension_congr δ hM I _ _ fun V e a => ?_).symm
    rw [comp_lift, comp_zeroAt, stepwise_app, iterates_zero, lift_snd_assoc]
  · obtain ⟨I, z, rfl⟩ : ∃ (I : S ⟶ β.all.carrier) (z : S ⟶ Z), p = lift I z :=
      ⟨p ≫ fst _ _, p ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
    rw [hg] at h ⊢
    rw [iterates_succ, h]
    let F' : (X.product D).carrier ⊗ (𝒩.N ⊗ Z) ⟶ D.carrier := (X.product D).carrier ◁ snd _ _ ≫ F
    have hF' : ∀ ⦃V : C⦄ (x : V ⟶ X.carrier) (d : V ⟶ D.carrier) (n : V ⟶ 𝒩.N) (z : V ⟶ Z),
        applyAt F' x d (lift n z) = applyAt F x d z := fun V x d n z => by
      rw [applyAt, applyAt, ← Category.assoc]
      refine congrArg (· ≫ F) ((lift_whiskerLeft ..).trans ?_)
      rw [lift_snd]
    have h₁ := β.pairExtension_congr δ δ hM F (G' := F') I
      (lift I (lift n z) ≫ β.stageExtension δ hM (δ.stepwise F)) z (lift n z)
      fun V e x y => by rw [comp_lift, hF']
    rw [h₁, ← stageExtension_graph]
    refine β.stageExtension_congr δ hM I _ _ fun V e a => ?_
    rw [comp_applyAt, lift_fst, lift_snd, comp_lift, comp_lift, ← Category.assoc e n, stepwise_app,
      stepwise_app, iterates_succ, hF']

/-- **`F̂†` is the extension of `F†`.** -/
theorem stageExtension_solution {f : X.carrier ⊗ Z ⟶ D.carrier}
    (hf : 𝒩.IsChainSup D (iterates 𝒩 F (toUnit Z ≫ δ.leastPoint)) f) :
    β.stageExtension δ hM f = β.semanticSolution δ hM F := by
  refine IsChainSup.unique (Ideal.separated _) (fun T p w => ?_)
    (β.semanticSolution_isChainSup δ hM F)
  obtain ⟨I, z, rfl⟩ : ∃ (I : T ⟶ β.all.carrier) (z : T ⟶ Z), p = lift I z :=
    ⟨p ≫ fst _ _, p ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  constructor
  · intro h S e n
    refine δ.all.trans ?_ (δ.all.reindex e h)
    rw [comp_lift, iterates_pairExtension, ← Category.assoc, comp_lift]
    refine (Ideal.relates_iff ..).mpr fun V d b hb => ?_
    rw [← Category.assoc, comp_lift, mem_stageExtension] at hb ⊢
    refine hb.map fun U c ⟨a, ha, hb⟩ => ⟨a, ha, D.trans hb ?_⟩
    rw [comp_lift, comp_lift, stepwise_app]
    exact hf.le _ _
  · intro h
    have hinc : 𝒩.IsIncreasing D (iterates 𝒩 F (toUnit Z ≫ δ.leastPoint)) :=
      iterates_increasing (fun _ _ _ _ _ z h h' => β.applyAt_monotone δ δ hM F h h' z)
        fun _ z d => by
          rw [← Category.assoc, toUnit_unique (z ≫ toUnit Z) (toUnit _)]
          exact δ.leastPoint_le d
    refine (Ideal.relates_iff ..).mpr fun S e b hb => ?_
    rw [← Category.assoc, comp_lift, mem_stageExtension] at hb
    obtain ⟨V, d, hd, a, ha, hb⟩ := hb
    have := hd
    refine Ideal.mem_reflect _ d ?_
    obtain ⟨U, c, hc, n, hn⟩ := (δ.basic_le_chainSup hM hinc hf _ _).mp hb
    have := hc
    refine Ideal.mem_reflect _ c ?_
    have k := (Ideal.relates_iff ..).mp (h (c ≫ d ≫ e) n) (𝟙 U) (c ≫ d ≫ b)
    rw [Category.id_comp, Category.id_comp, comp_lift, iterates_pairExtension] at k
    have k' := k ((β.mem_stageExtension δ hM _ _ _ _).mpr (Locally.here ⟨c ≫ a, ?_, ?_⟩))
    · simpa only [Category.assoc] using k'
    · have q := Ideal.mem_reindex _ ha c
      simpa only [Category.id_comp, Category.assoc] using q
    · rw [Category.id_comp, Category.id_comp, stepwise_app]
      rw [comp_lift] at hn
      simpa only [Category.assoc] using hn

/-! ## The comparison -/

section Comparison

variable {sX : Complete Z 𝒩 X ⟶ X.carrier} {sD : Complete Z 𝒩 D ⟶ D.carrier}
variable {sY : Complete Z 𝒩 Y ⟶ Y.carrier}
variable {tX : Complete Z 𝒩 β.all ⟶ β.all.carrier} {tY : Complete Z 𝒩 γ.all ⟶ γ.all.carrier}
variable {l : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 D}
variable {A : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 D}
variable {B : historyDiagram Z 𝒩 X ⊗ historyDiagram Z 𝒩 D ⟶ historyDiagram Z 𝒩 Y}

/-- `λ₀(*)` is the least generator. -/
theorem delayPoint_eq (hD : IsHistorySup sD) (hl : IsValueDelay l sD) :
    delayPoint l = toUnit Z ≫ δ.leastPoint := by
  have h₁ := hl.delayPoint_le hD δ.separated (𝟙 Z) (toUnit Z ≫ δ.leastPoint)
  rw [Category.id_comp] at h₁
  exact δ.separated h₁ (δ.leastPoint_le _)

include β hM in
/-- The iterates of `F` have a supremum `F†`. -/
theorem exists_solution :
    ∃ f : X.carrier ⊗ Z ⟶ D.carrier,
      𝒩.IsChainSup D (iterates 𝒩 F (toUnit Z ≫ δ.leastPoint)) f :=
  (δ.isOmegaCpo hM).exists_sup _
    (iterates_increasing (fun _ _ _ _ _ z h h' => β.applyAt_monotone δ δ hM F h h' z)
      fun _ z d => by
        rw [← Category.assoc, toUnit_unique (z ≫ toUnit Z) (toUnit _)]
        exact δ.leastPoint_le d)

/-- **The right-hand square: `s_{Y'} Φ(T̂) = H s_{X'}`**, for `H(x) = Ĝ(x, F̂†(x))`, with parameters
in `Z`. -/
theorem timedExtension_guardedOutput_realizes (hX : IsHistorySup sX) (hD : IsHistorySup sD)
    (hY : IsHistorySup sY) (hX' : IsHistorySup tX) (hY' : IsHistorySup tY)
    (hl : IsValueDelay l sD) (hA : RealizesPair sX sD sD A F) (hB : RealizesPair sX sD sY B G) :
    Realizes tX tY (β.timedExtension γ hM (guardedOutput l A B)) (β.semanticTrace γ δ hM F G) := by
  obtain ⟨f, hf⟩ := β.exists_solution δ hM F
  have hf' := hf
  rw [← δ.delayPoint_eq hD hl] at hf'
  have h₁ := guardedOutput_realizes hX hD β.separated δ.separated hl hA hB hf'
  have h₂ := β.timedExtension_realizes γ hM hX hY hX' hY' h₁
  have h₃ := β.stageExtension_graph δ γ hM G f (fst β.all.carrier Z) (snd _ _)
  rw [lift_fst_snd, Category.id_comp, Category.id_comp, β.stageExtension_solution δ hM F hf] at h₃
  rw [semanticTrace, ← h₃]
  exact h₂

/-- **The left-hand square: `Φ(Hist j_Y) Φ(T) = Φ(T̂) Φ(Hist j_X)`.** -/
theorem onComplete_incl_timedExtension (T : Causal Z 𝒩 X Y)
    (jX : IsMonotoneOver (D := X) (E := β.all) (fst X.carrier Z ≫ β.incl.arrow))
    (jY : IsMonotoneOver (D := Y) (E := γ.all) (fst Y.carrier Z ≫ γ.incl.arrow)) :
    onComplete (historyMap (𝒩 := 𝒩) (fst X.carrier Z ≫ β.incl.arrow) jX) ≫
        onComplete (β.timedExtension γ hM T) =
      onComplete T ≫ onComplete (historyMap (fst Y.carrier Z ≫ γ.incl.arrow) jY) := by
  rw [← onComplete_comp, β.incl_timedExtension γ hM T jX jY, onComplete_comp]

end Comparison

/-! ## The cartesian trace in `C⊥` -/

section Closed

open ObservedDcpo

variable (F : (X.product D).carrier ⊗ 𝟙_ C ⟶ D.carrier)
variable (G : (X.product D).carrier ⊗ 𝟙_ C ⟶ Y.carrier)

/-- **`h` extends `⟨G, F⟩`**: the effective map `h : X^all × D^all → Y^all × D^all` restricts to
`⟨G, F⟩` on `X × D`. -/
def ExtendsPair (h : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM ⊗ δ.domain hM) : Prop :=
  ∀ ⦃T : C⦄ (x : T ⟶ X.carrier) (d : T ⟶ D.carrier),
    lift ((x ≫ β.incl.arrow) ≫ β.toDomain hM) ((d ≫ δ.incl.arrow) ≫ δ.toDomain hM) ≫
        h.map.f.arrow =
      lift ((applyAt G x d (toUnit T) ≫ γ.incl.arrow) ≫ γ.toDomain hM)
        ((applyAt F x d (toUnit T) ≫ δ.incl.arrow) ≫ δ.toDomain hM)

/-- **`⟨G, F⟩` has a unique effective extension `⟨Ĝ, F̂⟩`** (Theorem 36.11 at stage zero). -/
theorem existsUnique_extendsPair : ∃! h, β.ExtendsPair γ δ hM F G h := by
  obtain ⟨g, hg, ug⟩ := β.existsUnique_effective_pair γ δ hM G
  obtain ⟨f, hf, uf⟩ := β.existsUnique_effective_pair δ δ hM F
  refine ⟨lift g f, fun T x d => ?_, fun h hh => ?_⟩
  · refine (comp_lift ..).trans ?_
    exact congrArg₂ (fun a b => lift a b) (hg x d) (hf x d)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      refine ug _ fun T x d => ?_
      have k := congrArg (· ≫ fst _ _) (hh x d)
      exact (Category.assoc ..).symm.trans (k.trans (lift_fst _ _))
    · rw [lift_snd]
      refine uf _ fun T x d => ?_
      have k := congrArg (· ≫ snd _ _) (hh x d)
      exact (Category.assoc ..).symm.trans (k.trans (lift_snd _ _))

variable {F G}

/-- The two components of an effective extension of `⟨G, F⟩`. -/
theorem ExtendsPair.apply {h : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM ⊗ δ.domain hM}
    (hh : β.ExtendsPair γ δ hM F G h) (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier) :
    lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ (h ≫ fst _ _).map.f.arrow =
        applyAt (β.pairExtension δ γ hM G) I J (toUnit T) ≫ γ.toDomain hM ∧
      lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ (h ≫ snd _ _).map.f.arrow =
        applyAt (β.pairExtension δ δ hM F) I J (toUnit T) ≫ δ.toDomain hM := by
  constructor
  · refine β.effective_pair_apply γ δ hM (h ≫ fst _ _) G (fun T x d => ?_) I J
    have k := congrArg (· ≫ fst _ _) (hh x d)
    exact (Category.assoc ..).symm.trans (k.trans (lift_fst _ _))
  · refine β.effective_pair_apply δ δ hM (h ≫ snd _ _) F (fun T x d => ?_) I J
    have k := congrArg (· ≫ snd _ _) (hh x d)
    exact (Category.assoc ..).symm.trans (k.trans (lift_snd _ _))

/-- The iterates in `C⊥` are those of the extension of `F`. -/
private theorem iterate_toDomain (f : β.domain hM ⊗ δ.domain hM ⟶ δ.domain hM)
    (hf : ∀ ⦃T : C⦄ (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier),
      lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ f.map.f.arrow =
        applyAt (β.pairExtension δ δ hM F) I J (toUnit T) ≫ δ.toDomain hM)
    (n : T ⟶ 𝒩.N) (I : T ⟶ β.all.carrier) :
    lift n (I ≫ β.toDomain hM) ≫ ObservedDcpo.iterate (𝒩 := 𝒩) f (δ.domain hM).bottom =
      (lift n (lift I (toUnit T)) ≫ iterates 𝒩 (β.pairExtension δ δ hM F)
        (toUnit (𝟙_ C) ≫ δ.leastPoint ≫ δ.incl.arrow)) ≫ δ.toDomain hM := by
  let u : 𝒩.N ⊗ β.all.carrier ⟶ (hM.idealDomain δ.gens).dcpo.A.carrier :=
    𝒩.N ◁ β.toDomain hM ≫ ObservedDcpo.iterate (𝒩 := 𝒩) f (δ.domain hM).bottom
  let w : 𝒩.N ⊗ β.all.carrier ⟶ (hM.idealDomain δ.gens).dcpo.A.carrier :=
    (lift (fst _ _) (lift (snd _ _) (toUnit _)) ≫ iterates 𝒩 (β.pairExtension δ δ hM F)
      (toUnit (𝟙_ C) ≫ δ.leastPoint ≫ δ.incl.arrow)) ≫ δ.toDomain hM
  have hu : ∀ ⦃S : C⦄ (n : S ⟶ 𝒩.N) (I : S ⟶ β.all.carrier), lift n I ≫ u =
      lift n (I ≫ β.toDomain hM) ≫
        ObservedDcpo.iterate (𝒩 := 𝒩) f (δ.domain hM).bottom := fun S n I =>
    (Category.assoc ..).symm.trans (congrArg (· ≫ _) (lift_whiskerLeft ..))
  have hw : ∀ ⦃S : C⦄ (n : S ⟶ 𝒩.N) (I : S ⟶ β.all.carrier), lift n I ≫ w =
      (lift n (lift I (toUnit S)) ≫ iterates 𝒩 (β.pairExtension δ δ hM F)
        (toUnit (𝟙_ C) ≫ δ.leastPoint ≫ δ.incl.arrow)) ≫ δ.toDomain hM := fun S n I => by
    rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd,
      toUnit_unique (lift n I ≫ toUnit _) (toUnit S)]
  rw [← hu, ← hw]
  refine 𝒩.induction_eq (fun S I => ?_) (fun S n I h => ?_) n I
  · rw [hu, hw, InverseDiagram.iterates_zero]
    refine (NumeralObject.iterate_zero _).trans ((δ.leastMap_arrow hM S).trans ?_)
    rw [← δ.toDomain_basic hM, ← δ.basic_incl_arrow, leastPoint]
    simp only [← Category.assoc]
    rw [toUnit_unique (toUnit S ≫ toUnit (𝟙_ C)) (toUnit S)]
  · rw [hu, hw] at h ⊢
    refine (NumeralObject.iterate_succ _ _).trans ?_
    refine (congrArg (fun t => lift (I ≫ β.toDomain hM) t ≫ f.map.f.arrow) h).trans ?_
    rw [hf, InverseDiagram.iterates_succ]

/-- **`F̂†` is the parameterized least fixed point (34.1) in `C⊥`.** -/
theorem dagger_apply (f : β.domain hM ⊗ δ.domain hM ⟶ δ.domain hM)
    (hf : ∀ ⦃T : C⦄ (I : T ⟶ β.all.carrier) (J : T ⟶ δ.all.carrier),
      lift (I ≫ β.toDomain hM) (J ≫ δ.toDomain hM) ≫ f.map.f.arrow =
        applyAt (β.pairExtension δ δ hM F) I J (toUnit T) ≫ δ.toDomain hM)
    (I : T ⟶ β.all.carrier) :
    (I ≫ β.toDomain hM) ≫ ((EffectivelyPointed.conway hM.overt).dagger f).map.f.arrow =
      (lift I (toUnit T) ≫ β.semanticSolution δ hM F) ≫ δ.toDomain hM := by
  have h₁ := ObservedDcpo.daggerArrow_isChainSup (𝒩 := 𝒩) f (δ.domain hM).bottom
  have h₂ := β.semanticSolution_isChainSup δ hM F
  have hr : ∀ ⦃S : C⦄ (I J : S ⟶ δ.all.carrier),
      (δ.domain hM).obj.dcpo.A.relates (I ≫ δ.toDomain hM) (J ≫ δ.toDomain hM) ↔
        δ.all.relates I J := fun S I J =>
      (OmegaCat.relates_iso (idealRoundedIso δ.gens).symm I J).symm
  refine Ideal.algebra_separated (hM.idealDomain δ.gens).dcpo ?_ ?_
  · refine (h₁ _ _).mpr fun S e n => ?_
    rw [← Category.assoc e, β.iterate_toDomain δ hM f hf, ← Category.assoc e]
    refine (hr _ _).mpr ?_
    have k := h₂.le n (lift (e ≫ I) (toUnit S))
    rw [comp_lift_assoc, toUnit_unique (e ≫ toUnit T) (toUnit S)]
    exact k
  · obtain ⟨J, hJ⟩ := δ.exists_toDomain hM
      ((I ≫ β.toDomain hM) ≫ ((EffectivelyPointed.conway hM.overt).dagger f).map.f.arrow)
    refine Eq.mpr (congrArg _ hJ) ((hr _ _).mpr ((h₂ _ _).mpr fun S e n => (hr _ _).mp ?_))
    have k := h₁.le n (e ≫ I ≫ β.toDomain hM)
    rw [← Category.assoc e, β.iterate_toDomain δ hM f hf] at k
    rw [comp_lift, toUnit_unique (e ≫ toUnit T) (toUnit S), Category.assoc e, ← hJ]
    rw [Category.assoc e I] at k
    exact Eq.mp (congrArg ((δ.domain hM).obj.dcpo.A.relates _)
      (Category.assoc e (I ≫ β.toDomain hM) _)) k

/-- **`H = Tr^{D'}_{X',Y'}(⟨Ĝ, F̂⟩)`**: the cartesian trace (34.2) of the effective extension of
`⟨G, F⟩` in the traced category `C⊥` is `x ↦ Ĝ(x, F̂†(x))`. -/
theorem trace_apply {h : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM ⊗ δ.domain hM}
    (hh : β.ExtendsPair γ δ hM F G h) (I : T ⟶ β.all.carrier) :
    (I ≫ β.toDomain hM) ≫
        ((EffectivelyPointed.trace hM.overt).trace (δ.domain hM) h).map.f.arrow =
      (lift I (toUnit T) ≫ β.semanticTrace γ δ hM F G) ≫ γ.toDomain hM := by
  let f := h ≫ snd (γ.domain hM) (δ.domain hM)
  have h₁ := β.dagger_apply δ hM f (fun T I J => (hh.apply β γ δ hM I J).2) I
  have h₂ := (hh.apply β γ δ hM I (lift I (toUnit T) ≫ β.semanticSolution δ hM F)).1
  rw [← h₁] at h₂
  rw [semanticTrace, comp_applyAt, lift_fst, lift_snd, ← h₂, EffectivelyPointed.trace_eq]
  refine (Category.assoc ..).symm.trans (congrArg (· ≫ _) ?_)
  refine (comp_lift ..).trans ?_
  exact congrArg (fun t => lift t _) (Category.comp_id _)

variable {sX : Complete (𝟙_ C) 𝒩 X ⟶ X.carrier} {sD : Complete (𝟙_ C) 𝒩 D ⟶ D.carrier}
variable {sY : Complete (𝟙_ C) 𝒩 Y ⟶ Y.carrier}
variable {tX : Complete (𝟙_ C) 𝒩 β.all ⟶ β.all.carrier}
variable {tY : Complete (𝟙_ C) 𝒩 γ.all ⟶ γ.all.carrier}
variable {l : later ρ (historyDiagram (𝟙_ C) 𝒩 D) ⟶ historyDiagram (𝟙_ C) 𝒩 D}
variable {A : historyDiagram (𝟙_ C) 𝒩 X ⊗ historyDiagram (𝟙_ C) 𝒩 D ⟶ historyDiagram (𝟙_ C) 𝒩 D}
variable {B : historyDiagram (𝟙_ C) 𝒩 X ⊗ historyDiagram (𝟙_ C) 𝒩 D ⟶ historyDiagram (𝟙_ C) 𝒩 Y}

/-- **Proposition 36.13.** Let `λ` be a value delay, let `A` and `B` realize `F` and `G`, and let
`T = Tr_g(⟨B, A⟩(id × λ))`. Let `h = ⟨Ĝ, F̂⟩` be the effective extension of `⟨G, F⟩` and
`H = Tr^{D'}_{X',Y'}(h)` its cartesian trace. Then both squares commute:
`Φ(Hist j_Y) Φ(T) = Φ(T̂) Φ(Hist j_X)` and `s_{Y'} Φ(T̂) = H s_{X'}`. -/
theorem trace_comparison (hX : IsHistorySup sX) (hD : IsHistorySup sD)
    (hY : IsHistorySup sY) (hX' : IsHistorySup tX) (hY' : IsHistorySup tY)
    (hl : IsValueDelay l sD) (hA : RealizesPair sX sD sD A F) (hB : RealizesPair sX sD sY B G)
    {h : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM ⊗ δ.domain hM}
    (hh : β.ExtendsPair γ δ hM F G h)
    (jX : IsMonotoneOver (D := X) (E := β.all) (fst X.carrier (𝟙_ C) ≫ β.incl.arrow))
    (jY : IsMonotoneOver (D := Y) (E := γ.all) (fst Y.carrier (𝟙_ C) ≫ γ.incl.arrow)) :
    (onComplete (historyMap (𝒩 := 𝒩) (fst X.carrier (𝟙_ C) ≫ β.incl.arrow) jX) ≫
        onComplete (β.timedExtension γ hM (guardedOutput l A B)) =
      onComplete (guardedOutput l A B) ≫
        onComplete (historyMap (fst Y.carrier (𝟙_ C) ≫ γ.incl.arrow) jY)) ∧
    onComplete (β.timedExtension γ hM (guardedOutput l A B)) ≫ tY ≫ γ.toDomain hM =
      (tX ≫ β.toDomain hM) ≫
        ((EffectivelyPointed.trace hM.overt).trace (δ.domain hM) h).map.f.arrow := by
  refine ⟨β.onComplete_incl_timedExtension γ hM _ jX jY, ?_⟩
  have k : onComplete (β.timedExtension γ hM (guardedOutput l A B)) ≫ tY =
      lift tX (familiesBase ρ _) ≫ β.semanticTrace γ δ hM F G :=
    β.timedExtension_guardedOutput_realizes γ δ hM F G hX hD hY hX' hY' hl hA hB
  rw [← Category.assoc, k, β.trace_apply γ δ hM hh tX, toUnit_unique (familiesBase ρ _) (toUnit _)]

end Closed

/-! ## `Hist F` and `σ_D` -/

/-- **Proposition 36.13 for `A = Hist F` and `λ = σ_D`**, with the suprema of histories of the
`Σ`-algebras `X`, `Y` and `D`: every ambient `F : X × D → D` has the realization `Hist F`, the least
generator supplies `σ_D`, and the two squares commute for every realization `B` of `G`. -/
theorem trace_comparison_history {X Y D : (Admitted.submonad ρ σ).Algebra}
    (β : ComputationBasis σ 𝒩 X.A) (γ : ComputationBasis σ 𝒩 Y.A) (δ : ComputationBasis σ 𝒩 D.A)
    (hM : ModelPrinciples ρ σ 𝒩)
    (F : (X.A.product D.A).carrier ⊗ 𝟙_ C ⟶ D.A.carrier)
    (G : (X.A.product D.A).carrier ⊗ 𝟙_ C ⟶ Y.A.carrier)
    {B : historyDiagram (𝟙_ C) 𝒩 X.A ⊗ historyDiagram (𝟙_ C) 𝒩 D.A ⟶
      historyDiagram (𝟙_ C) 𝒩 Y.A}
    (hB : RealizesPair (historySup _ hM.overt X) (historySup _ hM.overt D)
      (historySup _ hM.overt Y) B G) :
    ∃ h : β.domain hM ⊗ δ.domain hM ⟶ γ.domain hM ⊗ δ.domain hM, β.ExtendsPair γ δ hM F G h ∧
      let T := guardedOutput (prepend (𝟙_ C) 𝒩 δ.leastPoint_le) (historyPairMap 𝒩 F
        (hM.isMonotoneOver (Z := (Admitted.submonad ρ σ).productAlgebra X D) (δ.isDomain hM) F)) B
      onComplete (historyMap (𝒩 := 𝒩) _ (isMonotoneOver_fst β.incl)) ≫
          onComplete (β.timedExtension γ hM T) =
        onComplete T ≫ onComplete (historyMap _ (isMonotoneOver_fst γ.incl)) ∧
      onComplete (β.timedExtension γ hM T) ≫
          dcpoHistorySup (𝟙_ C) 𝒩 (Ideal.completionMonad.free.obj γ.gens) ≫ γ.toDomain hM =
        (dcpoHistorySup (𝟙_ C) 𝒩 (Ideal.completionMonad.free.obj β.gens) ≫ β.toDomain hM) ≫
          ((EffectivelyPointed.trace hM.overt).trace (δ.domain hM) h).map.f.arrow := by
  obtain ⟨h, hh, -⟩ := β.existsUnique_extendsPair γ δ hM F G
  have hA := hM.historyPairMap_realizes (X := X) (D := D) (δ.isDomain hM) F
  have hl := isValueDelay_prepend (Z := 𝟙_ C) δ.leastPoint_le (historySup_isSup hM.overt D)
    δ.separated
  refine ⟨h, hh, ?_⟩
  exact β.trace_comparison γ δ hM
    (tX := dcpoHistorySup (𝟙_ C) 𝒩 (Ideal.completionMonad.free.obj β.gens))
    (tY := dcpoHistorySup (𝟙_ C) 𝒩 (Ideal.completionMonad.free.obj γ.gens))
    (historySup_isSup hM.overt X) (historySup_isSup hM.overt D) (historySup_isSup hM.overt Y)
    (dcpoHistorySup_isSup _) (dcpoHistorySup_isSup _) hl hA hB hh
    (isMonotoneOver_fst β.incl) (isMonotoneOver_fst γ.incl)

end ComputationBasis

end EffectiveDomainTheory
