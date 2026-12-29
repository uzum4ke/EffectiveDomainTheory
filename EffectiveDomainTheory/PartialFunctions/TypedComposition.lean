import EffectiveDomainTheory.PartialFunctions.NumericalExponential
import EffectiveDomainTheory.DomainTheory.LiftedStrength

/-!
# Typed composition (§30.1)

The exponential universal property of `F` (Theorem 30.4) gives a semantic composition operation
`comp : F × F → F`. No program index is assigned to either input function.

* **Evaluation at generalized elements.** `(n, m) ∈ R_I ⇔ ev(I, n) = η m`
  (`FunctionObject.mem_graph_iff_ev`), and `ev(λh(x), n) = h(x, n)` (`FunctionObject.ev_lam`).
* **Sequential evaluation** `((f, g), n) ↦ μ_N L(ev_f)(ev_g(n))` is effective
  (`FunctionObject.seqEval`). Strength supplies the retained parameter `f` (Proposition 22.3);
  lifting and multiplication are effective (Theorem 22.2). It is defined with value `m` exactly
  when `ev_g(n) = η k` and `ev_f(k) = η m` for some `k` (`FunctionObject.seqEval_value`).
* **Composition** is the transpose of sequential evaluation (`FunctionObject.comp`), characterized
  by its evaluation triangle (`FunctionObject.ev_comp`). Its graph is the relational composite
  `R_{f∘g}(n, m) ⇔ ∃k [R_g(n, k) ∧ R_f(k, m)]` (`FunctionObject.mem_graph_comp`).
* **The monad laws give associativity** (`FunctionObject.comp_assoc_apply`,
  `FunctionObject.comp_assoc`). **The total identity function gives the unit**: it is the
  effective global point `FunctionObject.idPoint`, the transpose of `η ∘ π₂`, with diagonal graph
  (`FunctionObject.mem_graph_idPoint`, `FunctionObject.comp_id`, `FunctionObject.id_comp`).
* Since `comp` is a map of `EDcpoΣ`, functions given in an arbitrary context `X`, as effective
  maps `X → F`, are composed by `⟨k₁, k₂⟩ ≫ comp`. They are evaluated by `ev` and specialized by
  the transpose of Theorem 30.4, without code.

At effective points, composition is composition of `Σ`-partial functions
(`FunctionObject.usem_compPt_value`, in `FunctionPoints`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic PartialMapClassifier

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T : C}

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

/-! ## Evaluation at generalized elements -/

/-- `(n, m) ∈ R_I ⇔ ev(I, n) = η m`, read with the effective evaluation. -/
theorem mem_graph_iff_ev (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) (I ≫ graph ρ 𝒩) ↔
      lift I n ≫ (ev σ 𝒩 hD hbot hN).map.f.arrow = m ≫ (omegaLift ρ 𝒩.N).defined :=
  (evalDcpo_eq_iff 𝒩 I n m).symm

/-- Evaluation of a transpose: `ev(λh(x), n) = h(x, n)`. -/
theorem ev_lam (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    {X : ObservedDcpo ρ σ}
    (h : ObservedDcpo.prod X (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD)
    (x : T ⟶ X.dcpo.A.carrier) (n : T ⟶ 𝒩.N) :
    lift (x ≫ (lam σ 𝒩 hD hbot hN h).map.f.arrow) n ≫ (ev σ 𝒩 hD hbot hN).map.f.arrow =
      lift x n ≫ h.map.f.arrow := by
  have k := congrArg (fun k => lift x n ≫ k.map.f.arrow) (eval_triangle 𝒩 hD hbot hN h)
  simp only at k
  refine Eq.trans ?_ k
  change _ = lift x n ≫ lift (fst _ _ ≫ (lam σ 𝒩 hD hbot hN h).map.f.arrow) (snd _ _) ≫
    (ev σ 𝒩 hD hbot hN).map.f.arrow
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd]

/-! ## Sequential evaluation and composition -/

section Composition

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

variable (σ) in
/-- **Sequential evaluation** `((f, g), n) ↦ μ_N L(ev_f)(ev_g(n))`: the inner function `g` is
evaluated at `n` and the outer function `f` at the result. Strength supplies the retained
parameter `f` (Proposition 22.3); lifting and multiplication are effective (Theorem 22.2). -/
def seqEval :
    ObservedDcpo.prod (ObservedDcpo.prod (observed σ 𝒩 hD) (observed σ 𝒩 hD))
        (numeralsObs σ 𝒩 hD) ⟶ liftedObs σ 𝒩 hD :=
  ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodFst _ _)
      (ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodSnd _ _)
        (ObservedDcpo.prodSnd _ _) ≫ ev σ 𝒩 hD hbot hN) ≫
    Partial.strengthObs (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD) ≫
      Partial.mapObs (ev σ 𝒩 hD hbot hN) ≫ Partial.multObs (numeralsObs σ 𝒩 hD)

theorem seqEval_arrow : (seqEval σ 𝒩 hD hbot hN).map.f.arrow =
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (evalDcpo ρ 𝒩).f.arrow) ≫
      strength (omegaLift ρ) (carrier ρ 𝒩) 𝒩.N ≫
        (liftingFunctor isDominance_top (omegaLift ρ)).map (evalDcpo ρ 𝒩).f.arrow ≫
          bind isDominance_top (omegaLift ρ) (𝟙 _) := rfl

/-- **Sequential evaluation is defined with value `m`** exactly when `g(n)` is defined with some
value `k` and `f(k)` is defined with value `m`. -/
theorem seqEval_value (f g : T ⟶ carrier ρ 𝒩) (n m : T ⟶ 𝒩.N) :
    lift (lift f g) n ≫ (seqEval σ 𝒩 hD hbot hN).map.f.arrow =
        m ≫ (omegaLift ρ 𝒩.N).defined ↔
      ∃ k : T ⟶ 𝒩.N, lift g n ≫ (evalDcpo ρ 𝒩).f.arrow = k ≫ (omegaLift ρ 𝒩.N).defined ∧
        lift f k ≫ (evalDcpo ρ 𝒩).f.arrow = m ≫ (omegaLift ρ 𝒩.N).defined := by
  have e : lift (lift f g) n ≫ (seqEval σ 𝒩 hD hbot hN).map.f.arrow =
      (lift f (lift g n ≫ (evalDcpo ρ 𝒩).f.arrow) ≫ strength (omegaLift ρ) (carrier ρ 𝒩) 𝒩.N ≫
        (liftingFunctor isDominance_top (omegaLift ρ)).map (evalDcpo ρ 𝒩).f.arrow) ≫
          bind isDominance_top (omegaLift ρ) (𝟙 _) := by
    rw [seqEval_arrow, comp_lift_assoc]
    simp only [Category.assoc, lift_fst_assoc, comp_lift_assoc, lift_fst, lift_snd]
  rw [e, Partial.mult_value]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [← Category.assoc, Partial.map_value] at hb
    obtain ⟨y, hy, hm⟩ := hb
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value (omegaLift ρ) _ y).mp hy
    rw [lift_fst] at h₁
    rw [lift_snd] at h₂
    refine ⟨y ≫ snd _ _, h₂, ?_⟩
    rw [h₁, lift_comp_fst_snd]
    exact hm.symm
  · rintro ⟨k, hk, hm⟩
    refine ⟨m ≫ (omegaLift ρ 𝒩.N).defined, ?_, rfl⟩
    rw [← Category.assoc, Partial.map_value]
    refine ⟨lift f k, ?_, hm.symm⟩
    rw [Partial.strength_value, lift_fst, lift_snd, lift_fst, lift_snd]
    exact ⟨rfl, hk⟩

variable (σ) in
/-- **Typed composition** `comp : F × F → F`, `comp(f, g) = f ∘ g`: the transpose of sequential
evaluation under the exponential universal property (Theorem 30.4). No program index is assigned
to either input function. -/
def comp : ObservedDcpo.prod (observed σ 𝒩 hD) (observed σ 𝒩 hD) ⟶ observed σ 𝒩 hD :=
  lam σ 𝒩 hD hbot hN (seqEval σ 𝒩 hD hbot hN)

/-- The evaluation triangle for composition: `ev(comp(f, g), n) = μ L(ev_f)(ev_g(n))`. -/
theorem ev_comp :
    ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ comp σ 𝒩 hD hbot hN)
        (ObservedDcpo.prodSnd _ _) ≫ ev σ 𝒩 hD hbot hN = seqEval σ 𝒩 hD hbot hN :=
  eval_triangle 𝒩 hD hbot hN _

theorem comp_lift_comp (e : S ⟶ T) (f g : T ⟶ carrier ρ 𝒩) :
    e ≫ lift f g ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow =
      lift (e ≫ f) (e ≫ g) ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow := by
  rw [← Category.assoc, comp_lift]

/-- **The graph of a composite is the relational composite** of the graphs:
`(n, m) ∈ R_{f ∘ g} ⇔ ∃k [(n, k) ∈ R_g ∧ (k, m) ∈ R_f]`. The intermediate value is unique by
functionality. -/
theorem mem_graph_comp (f g : T ⟶ carrier ρ 𝒩) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((lift f g ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow) ≫ graph ρ 𝒩) ↔
      ∃ k : T ⟶ 𝒩.N, Mem ρ (lift n k) (g ≫ graph ρ 𝒩) ∧ Mem ρ (lift k m) (f ≫ graph ρ 𝒩) := by
  have k := ev_lam 𝒩 hD hbot hN (seqEval σ 𝒩 hD hbot hN) (lift f g) n
  rw [← evalDcpo_eq_iff]
  refine Iff.trans ⟨fun h => k.symm.trans h, fun h => k.trans h⟩ ?_
  rw [seqEval_value]
  exact exists_congr fun k => and_congr (evalDcpo_eq_iff 𝒩 g n k) (evalDcpo_eq_iff 𝒩 f k m)

/-- **Associativity** at generalized elements: `(f ∘ g) ∘ h = f ∘ (g ∘ h)`, from associativity of
relational composition (the monad laws of the lift). -/
theorem comp_assoc_apply (f g h : T ⟶ carrier ρ 𝒩) :
    lift (lift f g ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow) h ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow =
      lift f (lift g h ≫ (comp σ 𝒩 hD hbot hN).map.f.arrow) ≫
        (comp σ 𝒩 hD hbot hN).map.f.arrow := by
  apply carrier_ext
  intro S e n m
  simp only [comp_lift_comp, mem_graph_comp]
  constructor
  · rintro ⟨k, hk, j, hj, hm⟩
    exact ⟨j, ⟨k, hk, hj⟩, hm⟩
  · rintro ⟨j, ⟨k, hk, hj⟩, hm⟩
    exact ⟨k, hk, j, hj, hm⟩

variable (σ) in
/-- **The total identity function**, the transpose of `η ∘ π₂ : 1 × N → N⊥`. It is an effective
global point of `F`. -/
def idPoint : ObservedDcpo.terminal ⟶ observed σ 𝒩 hD :=
  lam σ 𝒩 hD hbot hN (ObservedDcpo.prodSnd _ _ ≫ Partial.etaObs (numeralsObs σ 𝒩 hD))

/-- The graph of the identity is the diagonal. -/
theorem mem_graph_idPoint (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((toUnit T ≫ (idPoint σ 𝒩 hD hbot hN).map.f.arrow) ≫ graph ρ 𝒩) ↔
      n = m := by
  have k := ev_lam 𝒩 hD hbot hN
    (ObservedDcpo.prodSnd ObservedDcpo.terminal _ ≫ Partial.etaObs (numeralsObs σ 𝒩 hD))
    (toUnit T) n
  rw [← evalDcpo_eq_iff]
  refine Iff.trans ⟨fun h => k.symm.trans h, fun h => k.trans h⟩ ?_
  change lift (toUnit T) n ≫ snd _ _ ≫ (omegaLift ρ 𝒩.N).defined = _ ↔ _
  rw [lift_snd_assoc]
  exact ⟨fun h => (cancel_mono _).mp h, fun h => by rw [h]⟩

/-- **Right unit** at generalized elements: `f ∘ id = f`. -/
theorem comp_id_apply (f : T ⟶ carrier ρ 𝒩) :
    lift f (toUnit T ≫ (idPoint σ 𝒩 hD hbot hN).map.f.arrow) ≫
      (comp σ 𝒩 hD hbot hN).map.f.arrow = f := by
  apply carrier_ext
  intro S e n m
  rw [comp_lift_comp, mem_graph_comp, ← Category.assoc, toUnit_unique (e ≫ toUnit T) (toUnit S)]
  simp only [mem_graph_idPoint]
  exact ⟨fun ⟨k, hk, hm⟩ => hk ▸ hm, fun h => ⟨n, rfl, h⟩⟩

/-- **Left unit** at generalized elements: `id ∘ g = g`. -/
theorem id_comp_apply (g : T ⟶ carrier ρ 𝒩) :
    lift (toUnit T ≫ (idPoint σ 𝒩 hD hbot hN).map.f.arrow) g ≫
      (comp σ 𝒩 hD hbot hN).map.f.arrow = g := by
  apply carrier_ext
  intro S e n m
  rw [comp_lift_comp, mem_graph_comp, ← Category.assoc, toUnit_unique (e ≫ toUnit T) (toUnit S)]
  simp only [mem_graph_idPoint]
  exact ⟨fun ⟨k, hk, hm⟩ => hm ▸ hk, fun h => ⟨m, h, rfl⟩⟩

/-- **Associativity of composition** as effective maps `(F × F) × F → F`. -/
theorem comp_assoc :
    ObservedDcpo.prodLift
        (ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodFst _ _)
          (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodSnd _ _) ≫ comp σ 𝒩 hD hbot hN)
        (ObservedDcpo.prodSnd _ _) ≫ comp σ 𝒩 hD hbot hN =
      ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodFst _ _)
        (ObservedDcpo.prodLift (ObservedDcpo.prodFst _ _ ≫ ObservedDcpo.prodSnd _ _)
          (ObservedDcpo.prodSnd _ _) ≫ comp σ 𝒩 hD hbot hN) ≫ comp σ 𝒩 hD hbot hN := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact comp_assoc_apply 𝒩 hD hbot hN (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)

/-- **Right unit** as effective maps: `comp ∘ (id, id_F ∘ !) = id`. -/
theorem comp_id :
    ObservedDcpo.prodLift (𝟙 _)
        (ObservedDcpo.toTerminal (observed σ 𝒩 hD) ≫ idPoint σ 𝒩 hD hbot hN) ≫
      comp σ 𝒩 hD hbot hN = 𝟙 _ := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact comp_id_apply 𝒩 hD hbot hN (𝟙 _)

/-- **Left unit** as effective maps: `comp ∘ (id_F ∘ !, id) = id`. -/
theorem id_comp :
    ObservedDcpo.prodLift
        (ObservedDcpo.toTerminal (observed σ 𝒩 hD) ≫ idPoint σ 𝒩 hD hbot hN) (𝟙 _) ≫
      comp σ 𝒩 hD hbot hN = 𝟙 _ := by
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  exact id_comp_apply 𝒩 hD hbot hN (𝟙 _)

end Composition

end FunctionObject

end EffectiveDomainTheory
