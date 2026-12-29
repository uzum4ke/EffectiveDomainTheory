import EffectiveDomainTheory.Foundations.FiniteQuantifiers

/-!
# Overtness of finite subsets (§30)

If `N` and `X` are overt, so is the object of finite subsets of `X` (`FinitePower.overt`). This
gives the overtness of the finite data of §30. The manuscript obtains it from an internal
enumeration of finite lists; here it is a direct induction over the steps `reach(n)`.

It suffices to quantify the universal `Σ`-predicate `s(A)` on finite subsets, with `s` in the
object `Pred = Σ^{Fin X}`. Every finite subset lies in some `reach(n)`, so

  `∃A. s(A)  ⇔  ∃n. Q(n, s)`,  `Q(n, s) :⇔ ∃A ∈ reach(n). s(A)`.

By overtness of `N` it remains to show that `Q(n, s) ∈ Σ` for all `n` and `s`. This is an
induction on `n`, uniformly in `s`. `Q(0, s) = s(∅) ∈ Σ`, and

  `Q(n + 1, s) = Q(n, s')`,  `s'(B) :⇔ ∃x. s(B ∪ {x})`,

where `s' ∈ Pred` by overtness of `X` (`FinitePower.adjoinPred`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T X : C}

namespace FinitePower

variable (𝒩 : NumeralObject C)

/-! ## Finite subsets as an object -/

/-- Adjoining an element, on the object of finite subsets. -/
def adjoinFin : (finite ρ X 𝒩 : C) ⊗ X ⟶ (finite ρ X 𝒩 : C) :=
  (finite ρ X 𝒩).factorThru (lift (fst _ _ ≫ (finite ρ X 𝒩).arrow) (snd _ _) ≫ adjoin ρ X)
    (adjoin_finite 𝒩 (Subobject.factors_comp_arrow _) _)

theorem adjoinFin_arrow (b : T ⟶ (finite ρ X 𝒩 : C)) (x : T ⟶ X) :
    lift b x ≫ adjoinFin 𝒩 ≫ (finite ρ X 𝒩).arrow =
      lift (b ≫ (finite ρ X 𝒩).arrow) x ≫ adjoin ρ X := by
  rw [adjoinFin, Subobject.factorThru_arrow, ← Category.assoc, comp_lift, lift_fst_assoc,
    lift_snd]

/-- The empty subset, on the object of finite subsets. -/
def emptyFin : 𝟙_ C ⟶ (finite ρ X 𝒩 : C) :=
  (finite ρ X 𝒩).factorThru (empty ρ X) (by
    simpa only [toUnit_unit, Category.id_comp] using empty_finite (ρ := ρ) (X := X) 𝒩 (𝟙_ C))

theorem emptyFin_arrow : emptyFin 𝒩 ≫ (finite ρ X 𝒩).arrow = empty ρ X :=
  Subobject.factorThru_arrow _ _ _

/-! ## The universal `Σ`-predicate -/

variable (ρ σ X) in
/-- `Pred = Σ^{Fin X}`, the `Σ`-valued predicates on finite subsets. -/
abbrev Pred : C := (ihom (finite ρ X 𝒩 : C)).obj (σ : C)

variable (ρ σ X) in
/-- The universal `Σ`-predicate `s(A)`. -/
abbrev univ : Subobject ((finite ρ X 𝒩 : C) ⊗ Pred ρ σ X 𝒩) :=
  ρ.homEquiv ((ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) ≫ σ.arrow)

theorem univ_admissible : Admissible ρ σ (univ ρ σ X 𝒩) := ⟨_, rfl⟩

theorem univ_factors (a : T ⟶ (finite ρ X 𝒩 : C)) (s : T ⟶ Pred ρ σ X 𝒩) :
    (univ ρ σ X 𝒩).Factors (lift a s) ↔
      Truth.Holds ρ (lift a s ≫ (ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) ≫ σ.arrow) :=
  (Truth.holds_comp _ _).symm

/-- `Q(n, s) :⇔ ∃A ∈ reach(n). s(A)`. -/
private abbrev reachBody (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X : C)
    (𝒩 : NumeralObject C) :
    Subobject ((finite ρ X 𝒩 : C) ⊗ (𝒩.N ⊗ Pred ρ σ X 𝒩)) :=
  pull (lift (fst _ _ ≫ (finite ρ X 𝒩).arrow) (snd _ _ ≫ fst _ _ ≫ reach ρ X 𝒩))
      (Family.universal ρ (Power (Ω := Ω) X)) ⊓
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (univ ρ σ X 𝒩)

variable (ρ σ X) in
/-- `Q(n, s) :⇔ ∃A ∈ reach(n). s(A)`. -/
def reachPred : Subobject (𝒩.N ⊗ Pred ρ σ X 𝒩) :=
  existsOn (finite ρ X 𝒩 : C) (reachBody ρ σ X 𝒩)

theorem factors_reachPred (n : T ⟶ 𝒩.N) (s : T ⟶ Pred ρ σ X 𝒩) :
    (reachPred ρ σ X 𝒩).Factors (lift n s) ↔ Locally T (fun S e =>
      ∃ a : S ⟶ (finite ρ X 𝒩 : C), Mem ρ (a ≫ (finite ρ X 𝒩).arrow) (e ≫ n ≫ reach ρ X 𝒩) ∧
        (univ ρ σ X 𝒩).Factors (lift a (e ≫ s))) := by
  rw [reachPred, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst,
    lift_snd, Category.assoc]

/-- Every finite subset lies in some `reach(n)`: `∃A. s(A) ⇔ ∃n. Q(n, s)`. -/
theorem existsOn_univ_eq :
    existsOn (finite ρ X 𝒩 : C) (univ ρ σ X 𝒩) = existsOn 𝒩.N (reachPred ρ σ X 𝒩) := by
  apply eq_of_holds
  intro T s
  rw [holds_existsOn, holds_existsOn]
  constructor
  · refine fun h => h.bind fun S e ⟨a, ha⟩ => ?_
    refine ((factors_finite 𝒩 (a ≫ (finite ρ X 𝒩).arrow)).mp
      (Subobject.factors_comp_arrow a)).map fun S' d ⟨n, hn⟩ => ⟨n, ?_⟩
    apply (factors_reachPred 𝒩 n _).mpr
    refine Locally.here ⟨d ≫ a, by simpa only [Category.id_comp, Category.assoc] using hn, ?_⟩
    simpa only [Category.id_comp, comp_lift, Category.assoc] using holds_precomp ha d
  · refine fun h => h.bind fun S e ⟨n, hn⟩ => ?_
    exact ((factors_reachPred 𝒩 n _).mp hn).map fun S' d ⟨a, _, ha⟩ =>
      ⟨a, by simpa only [Category.assoc] using ha⟩

/-! ## The step `s ↦ s'` -/

/-- `s'(B) :⇔ ∃x. s(B ∪ {x})`, in the variables `(B, s)`. -/
private abbrev adjoinBody (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X : C)
    (𝒩 : NumeralObject C) : Subobject ((finite ρ X 𝒩 : C) ⊗ Pred ρ σ X 𝒩) :=
  existsOn X (pull (lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ adjoinFin 𝒩) (snd _ _ ≫ snd _ _))
    (univ ρ σ X 𝒩))

private theorem factors_adjoinBody (b : T ⟶ (finite ρ X 𝒩 : C)) (s : T ⟶ Pred ρ σ X 𝒩) :
    (adjoinBody ρ σ X 𝒩).Factors (lift b s) ↔ Locally T (fun S e =>
      ∃ x : S ⟶ X, (univ ρ σ X 𝒩).Factors (lift (lift (e ≫ b) x ≫ adjoinFin 𝒩) (e ≫ s))) := by
  rw [holds_existsOn]
  simp only [holds_pull, comp_lift, lift_fst, lift_snd, ← Category.assoc]

private theorem adjoinBody_admissible (hX : Overt ρ σ X) :
    Admissible ρ σ (adjoinBody ρ σ X 𝒩) :=
  hX _ _ (admissible_pullback ρ σ _ (univ_admissible 𝒩))

variable (hX : Overt ρ σ X)

/-- The step `s ↦ s'`, `s'(B) :⇔ ∃x. s(B ∪ {x})`, which is `Σ`-valued by overtness of `X`. -/
def adjoinPred : Pred ρ σ X 𝒩 ⟶ Pred ρ σ X 𝒩 :=
  MonoidalClosed.curry (adjoinBody_admissible 𝒩 hX).choose

theorem univ_adjoinPred (b : T ⟶ (finite ρ X 𝒩 : C)) (s : T ⟶ Pred ρ σ X 𝒩) :
    (univ ρ σ X 𝒩).Factors (lift b (s ≫ adjoinPred 𝒩 hX)) ↔ Locally T (fun S e =>
      ∃ x : S ⟶ X, (univ ρ σ X 𝒩).Factors (lift (lift (e ≫ b) x ≫ adjoinFin 𝒩) (e ≫ s))) := by
  rw [← factors_adjoinBody, univ_factors]
  have k : lift b (s ≫ adjoinPred 𝒩 hX) ≫ (ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) =
      lift b s ≫ (adjoinBody_admissible 𝒩 hX).choose := by
    rw [adjoinPred, ← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, k, Category.assoc, Truth.holds_comp,
    (adjoinBody_admissible 𝒩 hX).choose_spec]

/-! ## The induction -/

theorem holds_name_reachPred (e : S ⟶ T) (n : T ⟶ 𝒩.N) (s : T ⟶ Pred ρ σ X 𝒩) :
    Truth.Holds ρ (e ≫ lift n s ≫ Truth.name ρ (reachPred ρ σ X 𝒩)) ↔
      (reachPred ρ σ X 𝒩).Factors (lift (e ≫ n) (e ≫ s)) := by
  rw [← Category.assoc, Truth.holds_name, comp_lift]

theorem holds_univ (e : S ⟶ T) (a : T ⟶ (finite ρ X 𝒩 : C)) (s : T ⟶ Pred ρ σ X 𝒩) :
    Truth.Holds ρ (e ≫ lift a s ≫ (ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) ≫ σ.arrow) ↔
      (univ ρ σ X 𝒩).Factors (lift (e ≫ a) (e ≫ s)) := by
  rw [univ_factors, ← comp_lift, Category.assoc]

/-- `Q(0, s) ⇔ s(∅)`. -/
theorem name_reachPred_zero (s : T ⟶ Pred ρ σ X 𝒩) :
    lift (𝒩.zeroAt T) s ≫ Truth.name ρ (reachPred ρ σ X 𝒩) =
      lift (toUnit T ≫ emptyFin 𝒩) s ≫ (ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) ≫ σ.arrow := by
  apply Truth.ext (ρ := ρ)
  intro S e
  have t : ∀ {V W : C} (d : V ⟶ W), d ≫ toUnit W ≫ emptyFin (ρ := ρ) (X := X) 𝒩 =
      toUnit V ≫ emptyFin 𝒩 := fun d => by rw [← Category.assoc, comp_toUnit]
  rw [holds_name_reachPred, holds_univ, 𝒩.comp_zeroAt, t, factors_reachPred]
  constructor
  · intro h
    apply (locally_holds_iff (univ ρ σ X 𝒩) (lift (toUnit S ≫ emptyFin 𝒩) (e ≫ s))).mp
    refine h.map fun S' d ⟨a, ha, hU⟩ => ?_
    rw [show d ≫ 𝒩.zeroAt S ≫ reach ρ X 𝒩 = 𝒩.zeroAt S' ≫ reach ρ X 𝒩 by
      rw [← Category.assoc d, 𝒩.comp_zeroAt], mem_reach_zero] at ha
    have k : a = toUnit S' ≫ emptyFin 𝒩 := (cancel_mono (finite ρ X 𝒩).arrow).mp (by
      rw [ha, Category.assoc, emptyFin_arrow])
    rw [comp_lift, t, ← k]
    exact hU
  · intro h
    refine Locally.here ⟨toUnit S ≫ emptyFin 𝒩, ?_, by simpa only [Category.id_comp] using h⟩
    rw [Category.id_comp, mem_reach_zero, Category.assoc, emptyFin_arrow]

/-- `Q(n + 1, s) ⇔ Q(n, s')`. -/
theorem name_reachPred_succ (n : T ⟶ 𝒩.N) (s : T ⟶ Pred ρ σ X 𝒩) :
    lift (n ≫ 𝒩.succ) s ≫ Truth.name ρ (reachPred ρ σ X 𝒩) =
      lift n (s ≫ adjoinPred 𝒩 hX) ≫ Truth.name ρ (reachPred ρ σ X 𝒩) := by
  apply Truth.ext (ρ := ρ)
  intro S e
  rw [holds_name_reachPred, holds_name_reachPred, factors_reachPred, factors_reachPred]
  constructor
  · refine fun h => h.bind fun S' d ⟨a, ha, hU⟩ => ?_
    have ha' : Mem ρ (a ≫ (finite ρ X 𝒩).arrow) (((d ≫ e ≫ n) ≫ 𝒩.succ) ≫ reach ρ X 𝒩) := by
      simpa only [Category.assoc] using ha
    rw [mem_reach_succ] at ha'
    refine ha'.map fun S'' d' ⟨B, x, hB, hBa⟩ => ?_
    have hBfin := finite_of_mem_reach 𝒩 (n := d' ≫ d ≫ e ≫ n) (by
      simpa only [Category.assoc] using hB)
    let b := (finite ρ X 𝒩).factorThru B hBfin
    have hb : b ≫ (finite ρ X 𝒩).arrow = B := Subobject.factorThru_arrow _ _ _
    refine ⟨b, by rw [hb]; simpa only [Category.assoc] using hB, ?_⟩
    have hba : lift b x ≫ adjoinFin 𝒩 = d' ≫ a := (cancel_mono (finite ρ X 𝒩).arrow).mp (by
      rw [Category.assoc, adjoinFin_arrow, hb, hBa, Category.assoc])
    have g : (univ ρ σ X 𝒩).Factors (lift b (((d' ≫ d) ≫ e ≫ s) ≫ adjoinPred 𝒩 hX)) := by
      rw [univ_adjoinPred]
      refine Locally.here ⟨x, ?_⟩
      rw [Category.id_comp, hba, Category.id_comp]
      simpa only [comp_lift, Category.assoc] using holds_precomp hU d'
    simpa only [Category.assoc] using g
  · refine fun h => h.bind fun S' d ⟨b, hb, hU⟩ => ?_
    have hU' : (univ ρ σ X 𝒩).Factors (lift b ((d ≫ e ≫ s) ≫ adjoinPred 𝒩 hX)) := by
      simpa only [Category.assoc] using hU
    rw [univ_adjoinPred] at hU'
    refine hU'.map fun S'' d' ⟨x, hx⟩ => ⟨lift (d' ≫ b) x ≫ adjoinFin 𝒩, ?_, ?_⟩
    · have g : Mem ρ (lift (d' ≫ b ≫ (finite ρ X 𝒩).arrow) x ≫ adjoin ρ X)
          (((d' ≫ d ≫ e ≫ n) ≫ 𝒩.succ) ≫ reach ρ X 𝒩) := by
        rw [mem_reach_succ]
        exact Locally.here ⟨d' ≫ b ≫ (finite ρ X 𝒩).arrow, x, by
          simpa only [Category.id_comp, Category.assoc] using hb.reindex d', by
          rw [Category.id_comp]⟩
      simpa only [Category.assoc, adjoinFin_arrow] using g
    · simpa only [Category.assoc] using hx

include hX in
/-- `Q(n, s) ∈ Σ` for all `n` and `s`, by induction on `n` uniformly in `s`. -/
theorem sigma_reachPred (n : T ⟶ 𝒩.N) (s : T ⟶ Pred ρ σ X 𝒩) :
    σ.Factors (lift n s ≫ Truth.name ρ (reachPred ρ σ X 𝒩)) := by
  let V : Subobject (𝒩.N ⊗ Pred ρ σ X 𝒩) := pull (Truth.name ρ (reachPred ρ σ X 𝒩)) σ
  let E : Subobject (𝒩.N ⊗ 𝟙_ C) :=
    forallOn ρ (Pred ρ σ X 𝒩) (pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) V)
  have hE : ∀ {T : C} (m : T ⟶ 𝒩.N) (t : T ⟶ 𝟙_ C), E.Factors (lift m t) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (s : S ⟶ Pred ρ σ X 𝒩),
        σ.Factors (lift (e ≫ m) s ≫ Truth.name ρ (reachPred ρ σ X 𝒩)) := by
    intro T m t
    simp only [E, V, holds_forallOn, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  have hall := 𝒩.induction E
    (fun ⦃T⦄ t => (hE _ t).mpr fun S e s => by
      rw [𝒩.comp_zeroAt, name_reachPred_zero]
      simpa only [Category.assoc] using Subobject.factors_comp_arrow (P := σ)
        (lift (toUnit S ≫ emptyFin 𝒩) s ≫ (ihom.ev (finite ρ X 𝒩 : C)).app (σ : C)))
    (fun ⦃T⦄ m t hm => (hE _ t).mpr fun S e s => by
      rw [← Category.assoc, name_reachPred_succ 𝒩 hX]
      exact (hE m t).mp hm e _)
    n (toUnit T)
  simpa only [Category.id_comp] using (hE n (toUnit T)).mp hall (𝟙 T) s

include hX in
/-- **Overtness of finite subsets**: if `N` and `X` are overt, so is the object of finite
subsets of `X`. -/
theorem overt (hN : Overt ρ σ 𝒩.N) : Overt ρ σ (finite ρ X 𝒩 : C) := by
  have key : Admissible ρ σ (existsOn (finite ρ X 𝒩 : C) (univ ρ σ X 𝒩)) := by
    rw [existsOn_univ_eq]
    apply hN
    have h := sigma_reachPred 𝒩 hX (fst _ _) (snd _ _)
    rw [lift_fst_snd, Category.id_comp, Truth.sigma_iff_admissible, Truth.homEquiv_name] at h
    exact h
  intro T P hP
  obtain ⟨f, hf⟩ := hP
  have hPU := classified_comp ρ ((finite ρ X 𝒩 : C) ◁ MonoidalClosed.curry f)
    ((ihom.ev (finite ρ X 𝒩 : C)).app (σ : C) ≫ σ.arrow)
  rw [← Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, hf] at hPU
  rw [hPU]
  change Admissible ρ σ (existsOn _ (pull _ (univ ρ σ X 𝒩)))
  rw [← existsOn_substitute]
  exact admissible_pullback ρ σ _ key

end FinitePower

end EffectiveDomainTheory
