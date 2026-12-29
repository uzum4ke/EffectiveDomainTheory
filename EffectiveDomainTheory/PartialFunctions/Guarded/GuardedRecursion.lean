import EffectiveDomainTheory.PartialFunctions.Guarded.LaterFunctor

/-!
# Constructed guarded fixed points (Theorem 34.19)

For `h : Z × ▷A → A` in inverse diagrams over `X` there is exactly one `h♯ : Z → A` with

  `h♯ = h ⟨id, next_A h♯⟩`

(`InverseDiagram.guarded_existsUnique`). The slices over the constant diagrams are the categories of
inverse diagrams over `X`, so the statement holds in each of them.

* **Finite prefixes** (`InverseDiagram.solutions`). A compatible prefix of a solution at `z ∈ Zₙ` is
  determined by its endpoint `a ∈ Aₙ`, since its component at `m ≤ n` is `a|ₘ`. So the prefixes are
  coded by the pairs `(z, a)` such that `a|ₘ = h(z|ₘ, next (a|ₘ))` for every `m ≤ n`. This is
  the largest subdiagram of `{(z, a) | a = h(z, next a)}` (`InverseDiagram.hereditary`).
* **Unique existence** of the prefix at every `z` is proved by internal induction on the stage
  (`InverseDiagram.solutions_unique`, `InverseDiagram.exists_solution`), with the recurrence

    `h♯₀ = h₀ ⟨id, !⟩`,   `h♯ₙ₊₁ = hₙ₊₁ ⟨id, h♯ₙ rₙ⟩`

  (`InverseDiagram.sharp_zero`, `InverseDiagram.sharp_succ`). The unique endpoints are the arrow
  `h♯`, and no choice is made.
* **Naturality in `Z`** (`InverseDiagram.comp_sharp`) is a consequence of uniqueness.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X Γ : C} {𝒩 : NumeralObject C}

include ρ in
/-- `m ≤ n + 1` exactly when `m ≤ n` or `m = n + 1`, as a case analysis. -/
theorem NumeralObject.le_succ_cases {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m (n ≫ 𝒩.succ)))
    {R : Subobject Γ} {w : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ m) (e ≫ n)) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ m = (e ≫ n) ≫ 𝒩.succ → R.Factors (e ≫ w)) :
    R.Factors w := by
  refine (locally_holds_iff R w).mp (((𝒩.factors_le _ _).mp h).map fun S e ⟨d, hd⟩ => ?_)
  refine 𝒩.cases_on ρ d (fun S' e' h0 => ?_) (fun S' e' k hk => ?_)
  · have hd' := congrArg (e' ≫ ·) hd
    simp only [← Category.assoc] at hd'
    rw [comp_lift, h0, 𝒩.zero_add] at hd'
    rw [← Category.assoc]
    refine h₂ (e' ≫ e) ?_
    simpa only [Category.assoc] using hd'
  · have hd' := congrArg (e' ≫ ·) hd
    simp only [← Category.assoc] at hd'
    rw [comp_lift, hk, 𝒩.succ_add, cancel_mono] at hd'
    rw [← Category.assoc]
    refine h₁ (e' ≫ e) ((𝒩.factors_le _ _).mpr (Locally.here ⟨k, ?_⟩))
    rw [Category.id_comp, Category.id_comp]
    simpa only [Category.assoc] using hd'

namespace InverseDiagram

/-! ## The largest subdiagram of a predicate -/

section Hereditary

variable (W : InverseDiagram 𝒩 X) (P : Subobject W.total)

/-- `{w | ∀ m ≤ stage w. w|ₘ ∈ P}`. -/
def hereditary : Subobject W.total :=
  forallAlong ρ ((𝒩.below W.stage).arrow ≫ fst _ _) (pull W.restrict P)

variable {W P}

theorem holds_hereditary (w : T ⟶ W.total) : (hereditary ρ W P).Factors w ↔
    ∀ ⦃S : C⦄ (e : S ⟶ T) (m : S ⟶ 𝒩.N) (w' : S ⟶ W.total), W.Res (e ≫ w) m w' →
      P.Factors w' := by
  rw [hereditary, holds_forall]
  constructor
  · rintro h S e m w' ⟨v, hv, rfl⟩
    rw [← holds_pull]
    refine h e v ?_
    rw [← Category.assoc, hv, lift_fst]
  · intro h S e v hv
    rw [holds_pull]
    refine h e (v ≫ (𝒩.below W.stage).arrow ≫ snd _ _) _ ⟨v, ?_, rfl⟩
    rw [← hv, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

theorem hereditary_self {w : T ⟶ W.total} (h : (hereditary ρ W P).Factors w) : P.Factors w :=
  (holds_hereditary ρ w).mp h (𝟙 T) _ w (by rw [Category.id_comp]; exact Res.refl w)

theorem hereditary_res {w w' : T ⟶ W.total} {m : T ⟶ 𝒩.N} (h : (hereditary ρ W P).Factors w)
    (hr : W.Res w m w') : (hereditary ρ W P).Factors w' :=
  (holds_hereditary ρ w').mpr fun _ e _ w'' hw =>
    (holds_hereditary ρ w).mp h e _ w'' ((hr.comp e).trans hw)

end Hereditary

variable [HasFiniteCoproducts C] {A B Z Z' : InverseDiagram 𝒩 X}

/-! ## Prefixes of solutions -/

section Prefixes

variable (h : Z ⊗ later ρ A ⟶ A)

/-- The equation `a = h(z, next a)`. -/
def equationLocus : Subobject (Z ⊗ A).total :=
  equalizerSubobject ((Z ◁ next ρ A) ≫ h).arrow (snd Z A).arrow

theorem factors_equationLocus (w : T ⟶ (Z ⊗ A).total) : (equationLocus ρ h).Factors w ↔
    w ≫ (Z ◁ next ρ A).arrow ≫ h.arrow = w ≫ (snd Z A).arrow := by
  rw [equationLocus, equalizerSubobject_factors_iff]
  rfl

/-- **The compatible prefixes of solutions**: the pairs `(z, a)` such that
`a|ₘ = h(z|ₘ, next (a|ₘ))` for every `m` up to the stage. -/
def solutions : Subobject (Z ⊗ A).total := hereditary ρ (Z ⊗ A) (equationLocus ρ h)

variable {ρ h}

theorem solutions_equation {w : T ⟶ (Z ⊗ A).total} (hw : (solutions ρ h).Factors w) :
    w ≫ (Z ◁ next ρ A).arrow ≫ h.arrow = w ≫ (snd Z A).arrow :=
  (factors_equationLocus ρ h w).mp (hereditary_self ρ hw)

/-- The endpoint of a prefix is determined by its value under `next`. -/
theorem solutions_ext {w w' : T ⟶ (Z ⊗ A).total} (hw : (solutions ρ h).Factors w)
    (hw' : (solutions ρ h).Factors w') (hz : w ≫ (fst Z A).arrow = w' ≫ (fst Z A).arrow)
    (ha : (w ≫ (snd Z A).arrow) ≫ (next ρ A).arrow = (w' ≫ (snd Z A).arrow) ≫ (next ρ A).arrow) :
    w = w' := by
  refine prod_hom_ext hz ?_
  have e : w ≫ (Z ◁ next ρ A).arrow = w' ≫ (Z ◁ next ρ A).arrow := by
    apply prod_hom_ext
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_fst, Category.assoc, ← comp_arrow,
        whiskerLeft_fst, hz]
    · rw [Category.assoc, ← comp_arrow, whiskerLeft_snd, Category.assoc, ← comp_arrow,
        whiskerLeft_snd, comp_arrow, ← Category.assoc, ← Category.assoc, ha]
  rw [← solutions_equation hw, ← solutions_equation hw', ← Category.assoc, e, Category.assoc]

/-- **There is at most one prefix at `z`**, by induction on the stage. -/
theorem solutions_unique {w w' : T ⟶ (Z ⊗ A).total} (hw : (solutions ρ h).Factors w)
    (hw' : (solutions ρ h).Factors w') (hz : w ≫ (fst Z A).arrow = w' ≫ (fst Z A).arrow) :
    w = w' := by
  let Γ : C := (Z ⊗ A).total ⊗ (Z ⊗ A).total
  let P : Subobject (𝒩.N ⊗ Γ) :=
    equalizerSubobject (snd _ _ ≫ fst _ _ ≫ (Z ⊗ A).stage) (fst _ _) ⊓
      (pull (snd _ _ ≫ fst _ _) (solutions ρ h) ⊓ (pull (snd _ _ ≫ snd _ _) (solutions ρ h) ⊓
        equalizerSubobject (snd _ _ ≫ fst _ _ ≫ (fst Z A).arrow)
          (snd _ _ ≫ snd _ _ ≫ (fst Z A).arrow)))
  let Q : Subobject (𝒩.N ⊗ Γ) := equalizerSubobject (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (w w' : T ⟶ (Z ⊗ A).total),
      P.Factors (lift n (lift w w')) ↔ w ≫ (Z ⊗ A).stage = n ∧ (solutions ρ h).Factors w ∧
        (solutions ρ h).Factors w' ∧ w ≫ (fst Z A).arrow = w' ≫ (fst Z A).arrow := by
    intro T n w w'
    simp only [P, holds_inf, holds_pull, equalizerSubobject_factors_iff, lift_snd_assoc,
      lift_fst_assoc, lift_fst, lift_snd]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (w w' : T ⟶ (Z ⊗ A).total),
      Q.Factors (lift n (lift w w')) ↔ w = w' := by
    intro T n w w'
    simp only [Q, equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst, lift_snd]
  refine (hQ (w ≫ (Z ⊗ A).stage) w w').mp (𝒩.induction_forall ρ P Q (fun T γ hγ => ?_)
    (fun T n ih γ hγ => ?_) _ _ ((hP _ w w').mpr ⟨rfl, hw, hw', hz⟩))
  · obtain ⟨w, w', rfl⟩ := exists_eq_lift γ
    obtain ⟨hs, hw, hw', hz⟩ := (hP _ _ _).mp hγ
    rw [hQ]
    have hs' : w' ≫ (Z ⊗ A).stage = 𝒩.zeroAt T := by rw [← fst_stage, ← hz, fst_stage, hs]
    refine solutions_ext hw hw' hz ?_
    rw [next_zero ρ ((snd_stage w).trans hs), next_zero ρ ((snd_stage w').trans hs'), snd_base,
      snd_base, ← fst_base, ← fst_base, hz]
  · obtain ⟨w, w', rfl⟩ := exists_eq_lift γ
    obtain ⟨hs, hw, hw', hz⟩ := (hP _ _ _).mp hγ
    rw [hQ]
    have hs' : w' ≫ (Z ⊗ A).stage = n ≫ 𝒩.succ := by rw [← fst_stage, ← hz, fst_stage, hs]
    have hn := 𝒩.le_succ (𝒩.le_refl n)
    obtain ⟨v, hv⟩ := exists_res (A := Z ⊗ A) (a := w) (m := n) (by rwa [hs])
    obtain ⟨v', hv'⟩ := exists_res (A := Z ⊗ A) (a := w') (m := n) (by rwa [hs'])
    have hz' : v ≫ (fst Z A).arrow = v' ≫ (fst Z A).arrow := by
      have k := (fst Z A).natural hv
      rw [hz] at k
      exact k.unique ((fst Z A).natural hv')
    have e : v = v' := (hQ n v v').mp (by
      have k := ih (𝟙 T) (lift v v')
      rw [Category.id_comp] at k
      exact k ((hP _ _ _).mpr ⟨hv.stage, hereditary_res ρ hw hv, hereditary_res ρ hw' hv', hz'⟩))
    refine solutions_ext hw hw' hz ?_
    rw [next_succ ρ ((snd_stage w).trans hs) ((snd Z A).natural hv),
      next_succ ρ ((snd_stage w').trans hs') ((snd Z A).natural hv'), e]

variable (ρ h) in
/-- The graph of the solution: `(w, z)` such that `w` is a prefix at `z`. -/
def solutionGraph : Subobject ((Z ⊗ A).total ⊗ Z.total) :=
  pull (fst _ _) (solutions ρ h) ⊓
    equalizerSubobject (fst _ _ ≫ (fst Z A).arrow) (snd _ _)

theorem factors_solutionGraph (w : T ⟶ (Z ⊗ A).total) (z : T ⟶ Z.total) :
    (solutionGraph ρ h).Factors (lift w z) ↔
      (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
  rw [solutionGraph, holds_inf, holds_pull, equalizerSubobject_factors_iff, lift_fst,
    lift_fst_assoc, lift_snd]

theorem factors_exists_solution (z : T ⟶ Z.total) :
    (existsOn _ (solutionGraph ρ h)).Factors z ↔
      ∃ w : T ⟶ (Z ⊗ A).total, (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
  rw [factors_existsOn_of_unique (solutionGraph ρ h) (fun S x w w' hw hw' => by
    rw [factors_solutionGraph] at hw hw'
    exact solutions_unique hw.1 hw'.1 (hw.2.trans hw'.2.symm)) z]
  simp only [factors_solutionGraph]

variable (ρ h) in
/-- The prefix at stage zero, `h₀(z, !)`. -/
theorem exists_solution_zero {z : T ⟶ Z.total} (hs : z ≫ Z.stage = 𝒩.zeroAt T) :
    ∃ w : T ⟶ (Z ⊗ A).total, (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
  let p : T ⟶ (Z ⊗ later ρ A).total := pair z ((z ≫ Z.base) ≫ laterZero ρ A)
    (by rw [hs, laterZero_stage]) (by rw [laterZero_base])
  have hp : p ≫ (Z ⊗ later ρ A).stage = 𝒩.zeroAt T := by rw [pair_stage, hs]
  have hb : p ≫ (Z ⊗ later ρ A).base = z ≫ Z.base := pair_base _ _ _ _
  let a : T ⟶ A.total := p ≫ h.arrow
  have has : a ≫ A.stage = 𝒩.zeroAt T := (stage_comp h p).trans hp
  have hab : a ≫ A.base = z ≫ Z.base := (base_comp h p).trans hb
  let w : T ⟶ (Z ⊗ A).total := pair z a (hs.trans has.symm) hab.symm
  have hw : (equationLocus ρ h).Factors w := by
    rw [factors_equationLocus]
    have e : w ≫ (Z ◁ next ρ A).arrow = p := by
      apply prod_hom_ext
      · rw [pair_whiskerLeft, pair_fst, pair_fst]
      · rw [pair_whiskerLeft, pair_snd, pair_snd, next_zero ρ has, hab]
    rw [← Category.assoc, e, pair_snd]
  refine ⟨w, (holds_hereditary ρ w).mpr fun S e m w' hr => ?_, pair_fst _ _ _ _⟩
  have hm : m = 𝒩.zeroAt S := by
    refine 𝒩.eq_zero_of_le_zero ρ ?_
    have k := hr.le
    rwa [Category.assoc, pair_stage, hs, 𝒩.comp_zeroAt] at k
  rw [hr.eq_self (by rw [hm, Category.assoc, pair_stage, hs, 𝒩.comp_zeroAt])]
  exact holds_precomp hw e

/-- The prefix at stage `n + 1`, `hₙ₊₁(z, w₀)`, from the prefix `w₀` at `z|ₙ`. -/
theorem exists_solution_succ {z z' : T ⟶ Z.total} {n : T ⟶ 𝒩.N}
    (hs : z ≫ Z.stage = n ≫ 𝒩.succ) (hz : Z.Res z n z') {w₀ : T ⟶ (Z ⊗ A).total}
    (hw₀ : (solutions ρ h).Factors w₀) (hz₀ : w₀ ≫ (fst Z A).arrow = z') :
    ∃ w : T ⟶ (Z ⊗ A).total, (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
  let a₀ : T ⟶ A.total := w₀ ≫ (snd Z A).arrow
  have hs₀ : a₀ ≫ A.stage = n := by rw [snd_stage, ← fst_stage, hz₀, hz.stage]
  have hb₀ : a₀ ≫ A.base = z ≫ Z.base := by rw [snd_base, ← fst_base, hz₀, hz.base]
  let p : T ⟶ (Z ⊗ later ρ A).total := pair z (a₀ ≫ laterSucc ρ A)
    (by rw [hs, laterSucc_stage, hs₀]) (by rw [laterSucc_base, hb₀])
  have hp : p ≫ (Z ⊗ later ρ A).stage = n ≫ 𝒩.succ := by rw [pair_stage, hs]
  have hb : p ≫ (Z ⊗ later ρ A).base = z ≫ Z.base := pair_base _ _ _ _
  let a : T ⟶ A.total := p ≫ h.arrow
  have has : a ≫ A.stage = n ≫ 𝒩.succ := (stage_comp h p).trans hp
  have hab : a ≫ A.base = z ≫ Z.base := (base_comp h p).trans hb
  -- the restriction of `a` to stage `n` is `a₀`, since `h` is natural
  have hr : A.Res a n a₀ := by
    have e : w₀ ≫ (Z ◁ next ρ A).arrow = pair z' (a₀ ≫ (next ρ A).arrow)
        (by rw [hz.stage, stage_comp, hs₀]) (by rw [hz.base, base_comp, hb₀]) := by
      apply prod_hom_ext
      · rw [Category.assoc, ← comp_arrow, whiskerLeft_fst, pair_fst, hz₀]
      · rw [Category.assoc, ← comp_arrow, whiskerLeft_snd, pair_snd, comp_arrow, Category.assoc]
    have k : (Z ⊗ later ρ A).Res p n (w₀ ≫ (Z ◁ next ρ A).arrow) := by
      rw [e]
      refine res_pair hz ?_ _ _ _ _
      have k := next_res ρ a₀
      rwa [hs₀] at k
    have k' := h.natural k
    rwa [Category.assoc, solutions_equation hw₀] at k'
  let w : T ⟶ (Z ⊗ A).total := pair z a (hs.trans has.symm) hab.symm
  have hw : (equationLocus ρ h).Factors w := by
    rw [factors_equationLocus]
    have e : w ≫ (Z ◁ next ρ A).arrow = p := by
      apply prod_hom_ext
      · rw [pair_whiskerLeft, pair_fst, pair_fst]
      · rw [pair_whiskerLeft, pair_snd, pair_snd, next_succ ρ has hr]
    rw [← Category.assoc, e, pair_snd]
  have hwr : (Z ⊗ A).Res w n w₀ := by
    rw [prod_res, pair_fst, pair_snd, hz₀]
    exact ⟨hz, hr⟩
  refine ⟨w, (holds_hereditary ρ w).mpr fun S e m w' hr => ?_, pair_fst _ _ _ _⟩
  have hws : (e ≫ w) ≫ (Z ⊗ A).stage = (e ≫ n) ≫ 𝒩.succ := by
    rw [Category.assoc, pair_stage, hs, Category.assoc]
  have hm := hr.le
  rw [hws] at hm
  refine 𝒩.le_succ_cases ρ hm (fun S' d hd => ?_) (fun S' d hd => ?_)
  · -- below `n` the prefix is that of `w₀`
    have k := (hr.comp d)
    rw [← Category.assoc] at k
    have k' := hwr.comp (d ≫ e)
    refine (holds_hereditary ρ w₀).mp hw₀ (d ≫ e) (d ≫ m) (d ≫ w') (k'.through ?_ k)
    rwa [Category.assoc]
  · rw [(hr.comp d).eq_self (by rw [Category.assoc d, hws, hd, Category.assoc d]),
      ← Category.assoc]
    exact holds_precomp hw (d ≫ e)

variable (ρ h) in
/-- **There is a prefix at every `z`**, by induction on the stage. -/
theorem exists_solution (z : T ⟶ Z.total) :
    ∃ w : T ⟶ (Z ⊗ A).total, (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
  let P : Subobject (𝒩.N ⊗ Z.total) := equalizerSubobject (snd _ _ ≫ Z.stage) (fst _ _)
  let Q : Subobject (𝒩.N ⊗ Z.total) := pull (snd _ _) (existsOn _ (solutionGraph ρ h))
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (z : T ⟶ Z.total),
      P.Factors (lift n z) ↔ z ≫ Z.stage = n := by
    intro T n z
    rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (z : T ⟶ Z.total), Q.Factors (lift n z) ↔
      ∃ w : T ⟶ (Z ⊗ A).total, (solutions ρ h).Factors w ∧ w ≫ (fst Z A).arrow = z := by
    intro T n z
    rw [holds_pull, lift_snd, factors_exists_solution]
  refine (hQ (z ≫ Z.stage) z).mp (𝒩.induction_forall ρ P Q (fun T z hz => ?_)
    (fun T n ih z hz => ?_) _ _ ((hP _ z).mpr rfl))
  · exact (hQ _ _).mpr (exists_solution_zero ρ h ((hP _ _).mp hz))
  · have hs := (hP _ _).mp hz
    obtain ⟨z', hz'⟩ := exists_res (A := Z) (a := z) (m := n)
      (by rw [hs]; exact 𝒩.le_succ (𝒩.le_refl n))
    have k := ih (𝟙 T) z'
    rw [Category.id_comp] at k
    obtain ⟨w₀, hw₀, hz₀⟩ := (hQ _ _).mp (k ((hP _ _).mpr hz'.stage))
    exact (hQ _ _).mpr (exists_solution_succ hs hz' hw₀ hz₀)

end Prefixes

/-! ## The guarded fixed point -/

section Sharp

variable (h : Z ⊗ later ρ A ⟶ A)

/-- `z ↦ (z, h♯ z)`. -/
def sharpGraph : Z.total ⟶ (Z ⊗ A).total := (exists_solution ρ h (𝟙 Z.total)).choose

theorem sharpGraph_fst : sharpGraph ρ h ≫ (fst Z A).arrow = 𝟙 _ :=
  (exists_solution ρ h (𝟙 Z.total)).choose_spec.2

theorem sharpGraph_solutions (z : T ⟶ Z.total) :
    (solutions ρ h).Factors (z ≫ sharpGraph ρ h) :=
  holds_precomp (exists_solution ρ h (𝟙 Z.total)).choose_spec.1 z

theorem sharpGraph_res {z z' : T ⟶ Z.total} {m : T ⟶ 𝒩.N} (hz : Z.Res z m z') :
    (Z ⊗ A).Res (z ≫ sharpGraph ρ h) m (z' ≫ sharpGraph ρ h) := by
  have hs : (z ≫ sharpGraph ρ h) ≫ (Z ⊗ A).stage = z ≫ Z.stage := by
    rw [← fst_stage, Category.assoc z (sharpGraph ρ h), sharpGraph_fst, Category.comp_id]
  obtain ⟨w, hw⟩ := exists_res (A := Z ⊗ A) (a := z ≫ sharpGraph ρ h) (m := m)
    (by rw [hs]; exact hz.le)
  have e : w = z' ≫ sharpGraph ρ h := by
    refine solutions_unique (hereditary_res ρ (sharpGraph_solutions ρ h z) hw)
      (sharpGraph_solutions ρ h z') ?_
    have k := (fst Z A).natural hw
    rw [Category.assoc, sharpGraph_fst, Category.comp_id] at k
    rw [Category.assoc, sharpGraph_fst, Category.comp_id]
    exact k.unique hz
  rwa [← e]

/-- **The guarded fixed point** `h♯ : Z → A` of `h : Z × ▷A → A`. -/
def sharp : Z ⟶ A where
  arrow := sharpGraph ρ h ≫ (snd Z A).arrow
  stage := by rw [snd_stage, ← fst_stage, sharpGraph_fst, Category.id_comp]
  base := by rw [snd_base, ← fst_base, sharpGraph_fst, Category.id_comp]
  natural T a b m hr := by
    rw [← Category.assoc, ← Category.assoc]
    exact (snd Z A).natural (sharpGraph_res ρ h hr)

theorem sharpGraph_eq : sharpGraph ρ h = (lift (𝟙 Z) (sharp ρ h)).arrow := by
  apply prod_hom_ext
  · rw [sharpGraph_fst, ← comp_arrow, lift_fst, id_arrow]
  · rw [← comp_arrow, lift_snd]
    rfl

/-- **The fixed-point equation** `h♯ = h ⟨id, next_A h♯⟩`. -/
theorem sharp_equation : lift (𝟙 Z) (sharp ρ h ≫ next ρ A) ≫ h = sharp ρ h := by
  have e : lift (𝟙 Z) (sharp ρ h ≫ next ρ A) = lift (𝟙 Z) (sharp ρ h) ≫ Z ◁ next ρ A := by
    rw [lift_whiskerLeft]
  apply hom_ext
  have k := solutions_equation (sharpGraph_solutions ρ h (𝟙 Z.total))
  rw [Category.id_comp, sharpGraph_eq, ← comp_arrow, ← comp_arrow, ← comp_arrow, lift_snd,
    ← Category.assoc, ← e] at k
  exact k

variable {ρ h} in
/-- **The recurrence is forced for every solution.** -/
theorem eq_sharp {g : Z ⟶ A} (hg : lift (𝟙 Z) (g ≫ next ρ A) ≫ h = g) : g = sharp ρ h := by
  have hG : (lift (𝟙 Z) g) ≫ (Z ◁ next ρ A) ≫ h = lift (𝟙 Z) g ≫ snd Z A := by
    rw [← Category.assoc, lift_whiskerLeft, hg, lift_snd]
  have hsol : (solutions ρ h).Factors (lift (𝟙 Z) g).arrow := by
    refine (holds_hereditary ρ _).mpr fun S e m w' hr => ?_
    have hz := (fst Z A).natural hr
    rw [Category.assoc, ← comp_arrow, lift_fst, id_arrow, Category.comp_id] at hz
    rw [hr.unique ((lift (𝟙 Z) g).natural hz), factors_equationLocus]
    have k := congrArg (fun t => (w' ≫ (fst Z A).arrow) ≫ Hom.arrow t) hG
    simp only [comp_arrow] at k
    rw [Category.assoc (w' ≫ _), Category.assoc (w' ≫ _)]
    exact k
  have e : (lift (𝟙 Z) g).arrow = sharpGraph ρ h := by
    refine solutions_unique hsol ?_ ?_
    · have k := sharpGraph_solutions ρ h (𝟙 Z.total)
      rwa [Category.id_comp] at k
    · rw [sharpGraph_fst, ← comp_arrow, lift_fst, id_arrow]
  apply hom_ext
  change g.arrow = sharpGraph ρ h ≫ (snd Z A).arrow
  rw [← e, ← comp_arrow, lift_snd]

/-- **Theorem 34.19.** For `h : Z × ▷A → A` there is a unique `h♯ : Z → A` such that
`h♯ = h ⟨id, next_A h♯⟩`, in inverse diagrams over every `X`. -/
theorem guarded_existsUnique : ∃! g : Z ⟶ A, lift (𝟙 Z) (g ≫ next ρ A) ≫ h = g :=
  ⟨sharp ρ h, sharp_equation ρ h, fun _ hg => eq_sharp hg⟩

/-- **Naturality in `Z`**: `(h (k × ▷A))♯ = h♯ k`. -/
theorem comp_sharp (k : Z' ⟶ Z) : sharp ρ ((k ▷ later ρ A) ≫ h) = k ≫ sharp ρ h := by
  refine (eq_sharp ?_).symm
  rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
  have e : lift k ((k ≫ sharp ρ h) ≫ next ρ A) =
      k ≫ lift (𝟙 Z) (sharp ρ h ≫ next ρ A) := by
    rw [comp_lift, Category.comp_id, Category.assoc]
  rw [e, Category.assoc, sharp_equation]

/-- The equation at a generalized element. -/
theorem sharp_apply (z : T ⟶ Z.total) : z ≫ (sharp ρ h).arrow =
    pair z ((z ≫ (sharp ρ h).arrow) ≫ (next ρ A).arrow)
      (by rw [stage_comp, stage_comp]) (by rw [base_comp, base_comp]) ≫ h.arrow := by
  have k := congrArg (fun t => z ≫ Hom.arrow t) (sharp_equation ρ h)
  simp only [comp_arrow] at k
  rw [← Category.assoc, comp_lift_arrow] at k
  refine k.symm.trans (congrArg (· ≫ h.arrow) (prod_hom_ext ?_ ?_))
  · rw [pair_fst, pair_fst, id_arrow, Category.comp_id]
  · rw [pair_snd, pair_snd, comp_arrow, Category.assoc]

/-- **The recurrence at zero**: `h♯₀ = h₀ ⟨id, !⟩`. -/
theorem sharp_zero {z : T ⟶ Z.total} (hz : z ≫ Z.stage = 𝒩.zeroAt T) : z ≫ (sharp ρ h).arrow =
    pair z ((z ≫ Z.base) ≫ laterZero ρ A) (by rw [hz, laterZero_stage])
      (by rw [laterZero_base]) ≫ h.arrow := by
  refine (sharp_apply ρ h z).trans (congrArg (· ≫ h.arrow) (prod_hom_ext ?_ ?_))
  · rw [pair_fst, pair_fst]
  · rw [pair_snd, pair_snd, next_zero ρ (by rw [stage_comp, hz]), base_comp]

/-- **The recurrence at a successor**: `h♯ₙ₊₁ = hₙ₊₁ ⟨id, h♯ₙ rₙ⟩`. -/
theorem sharp_succ {z z' : T ⟶ Z.total} {n : T ⟶ 𝒩.N} (hz : z ≫ Z.stage = n ≫ 𝒩.succ)
    (hr : Z.Res z n z') : z ≫ (sharp ρ h).arrow =
      pair z ((z' ≫ (sharp ρ h).arrow) ≫ laterSucc ρ A)
        (by rw [hz, laterSucc_stage, stage_comp, hr.stage])
        (by rw [laterSucc_base, base_comp, hr.base]) ≫ h.arrow := by
  refine (sharp_apply ρ h z).trans (congrArg (· ≫ h.arrow) (prod_hom_ext ?_ ?_))
  · rw [pair_fst, pair_fst]
  · rw [pair_snd, pair_snd, next_succ ρ (by rw [stage_comp, hz]) ((sharp ρ h).natural hr)]

end Sharp

end InverseDiagram

end EffectiveDomainTheory
