import EffectiveDomainTheory.TypedComposition

/-!
# Totality is not an observation (Example 30.3)

Let `Tot(f)` assert that the Ω-partial function represented by `f ∈ F` is defined at every
natural number, `Tot(I) ⇔ ∀n ∃m. (n, m) ∈ R_I` (`FunctionObject.totalLocus`). It is an upper
predicate on `F` (`FunctionObject.totality`), since graphs grow with the order of `F`
(`FunctionObject.graph_mono`).

* **Arithmetic.** Addition is iteration of the successor, `d + x = s^d(x)`
  (`NumeralObject.add`). Induction for implications between predicates
  (`NumeralObject.induction_imp`) and for equations (`NumeralObject.induction_eq`) gives
  `x + 0 = x`, `d + (x + 1) = (d + x) + 1` and commutativity. The strict order is
  `i < k ⇔ ∃d. d + (i + 1) = k` (`NumeralObject.lt`), and it is irreflexive: `k < k` makes
  the context degenerate (`NumeralObject.degenerate_of_lt_self`), by `0 ≠ n + 1` and
  injectivity of the successor.
* **The chain.** Iterating `(k, A) ↦ (k + 1, A ∪ {(k, k)})` from `(0, ∅)` gives the codes
  `g_k = {(i, i) | i < k}` (`FunctionObject.stage`, `FunctionObject.stage_mem`), finite and
  functional, hence finite partial graphs: the graphs of the identity on the initial segment
  below `k` (`FunctionObject.chainGraph`). They increase (`FunctionObject.chainGraph_le_add`),
  so the principal ideals `↓g_k` (`FunctionObject.chainPoint`) form a chain, and
  `{J | ∃k. J ≤ ↓g_k}` is an ideal of `F` (`FunctionObject.chainIdeal`).
* **Its supremum is the total identity function**: the graph of the supremum is the diagonal
  (`FunctionObject.mem_graph_chainSup`), so the supremum is the effective identity point
  `FunctionObject.idPoint` (`FunctionObject.chainSup_eq_idPoint`), and it is total
  (`FunctionObject.total_chainSup`).
* **No member of the chain is total**: `g_k` is undefined at `k`, so a total `J ≤ ↓g_k` makes
  the context degenerate (`FunctionObject.degenerate_of_total_le`).
* **Hence totality is not Scott open** (`FunctionObject.not_isScott_totality`): Scott openness
  would put a total element in the chain, so the whole topos would be degenerate. Since the
  observations of `F` are Scott open, **totality does not belong to `O_F`**
  (`FunctionObject.totality_not_mem_obs`).

The manuscript's further remark, that in the effective topos the restriction of `Tot` to
`PtΣ(F)` is not even `Σ`-classified, is Theorem 36.3 and belongs to the model comparison of
Part II.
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

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## Induction for implications and equations -/

variable (ρ) in
include ρ in
/-- **Induction for implications** `P(n, γ) ⇒ Q(n, γ)`, with the induction hypothesis available
in every later context. -/
theorem induction_imp (P Q : Subobject (𝒩.N ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (𝒩.zeroAt T) γ) →
      Q.Factors (lift (𝒩.zeroAt T) γ))
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      (∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (lift (e ≫ n) (e ≫ γ)) →
        Q.Factors (lift (e ≫ n) (e ≫ γ))) →
      P.Factors (lift (n ≫ 𝒩.succ) γ) → Q.Factors (lift (n ≫ 𝒩.succ) γ))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (h : P.Factors (lift n γ)) : Q.Factors (lift n γ) := by
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), (implies ρ P Q).Factors (lift n γ) ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (lift (e ≫ n) (e ≫ γ)) →
        Q.Factors (lift (e ≫ n) (e ≫ γ)) := by
    intro T n γ
    simp only [holds_implies, comp_lift]
  have k := 𝒩.induction (implies ρ P Q)
    (fun T γ => (hA _ γ).mpr fun S e he => by
      rw [comp_zeroAt] at he ⊢
      exact h0 (e ≫ γ) he)
    (fun T n γ ih => (hA _ γ).mpr fun S e he => by
      have k := hs (e ≫ n) (e ≫ γ) (fun S' e' h' => by
        have k := (hA n γ).mp ih (e' ≫ e) (by simpa only [Category.assoc] using h')
        simpa only [Category.assoc] using k) (by simpa only [Category.assoc] using he)
      simpa only [Category.assoc] using k)
    n γ
  have k' := (hA n γ).mp k (𝟙 T) (by simpa only [Category.id_comp] using h)
  simpa only [Category.id_comp] using k'

/-- **Induction for equations**: two arrows out of `N × Γ` agree when they agree at `0` and
agreement is preserved by the successor. -/
theorem induction_eq {f g : 𝒩.N ⊗ Γ ⟶ X}
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (𝒩.zeroAt T) γ ≫ f = lift (𝒩.zeroAt T) γ ≫ g)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), lift n γ ≫ f = lift n γ ≫ g →
      lift (n ≫ 𝒩.succ) γ ≫ f = lift (n ≫ 𝒩.succ) γ ≫ g)
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) : lift n γ ≫ f = lift n γ ≫ g := by
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      (pull (lift f g) (graph (𝟙 X))).Factors (lift n γ) ↔ lift n γ ≫ f = lift n γ ≫ g := by
    intro T n γ
    rw [holds_pull, comp_lift, factors_graph_id]
  exact (hA n γ).mp (𝒩.induction _ (fun T γ => (hA _ γ).mpr (h0 γ))
    (fun T n γ h => (hA _ γ).mpr (hs n γ ((hA n γ).mp h))) n γ)

/-! ## Addition -/

/-- Addition by iteration of the successor, `d + x = s^d(x)`. -/
def add : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N := 𝒩.iter (𝟙 𝒩.N) 𝒩.succ

omit [Regular C] in
theorem zero_add (x : T ⟶ 𝒩.N) : lift (𝒩.zeroAt T) x ≫ 𝒩.add = x := by
  rw [add, iter_zero, Category.comp_id]

omit [Regular C] in
theorem succ_add (d x : T ⟶ 𝒩.N) :
    lift (d ≫ 𝒩.succ) x ≫ 𝒩.add = (lift d x ≫ 𝒩.add) ≫ 𝒩.succ := by
  rw [add, iter_succ, Category.assoc]

theorem add_zero (d : T ⟶ 𝒩.N) : lift d (𝒩.zeroAt T) ≫ 𝒩.add = d := by
  have hf : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝟙_ C),
      lift n γ ≫ lift (fst _ _) (𝒩.zeroAt _) ≫ 𝒩.add = lift n (𝒩.zeroAt T) ≫ 𝒩.add := by
    intro T n γ
    rw [← Category.assoc, comp_lift, lift_fst, comp_zeroAt]
  have k := 𝒩.induction_eq (Γ := 𝟙_ C) (f := lift (fst _ _) (𝒩.zeroAt _) ≫ 𝒩.add)
    (g := fst _ _)
    (fun T γ => by rw [hf, lift_fst, zero_add])
    (fun T n γ h => by rw [hf, lift_fst, succ_add, ← hf n γ, h, lift_fst])
    d (toUnit T)
  rwa [hf, lift_fst] at k

theorem add_succ (d x : T ⟶ 𝒩.N) :
    lift d (x ≫ 𝒩.succ) ≫ 𝒩.add = (lift d x ≫ 𝒩.add) ≫ 𝒩.succ := by
  have hf : ∀ {T : C} (n γ : T ⟶ 𝒩.N),
      lift n γ ≫ lift (fst _ _) (snd _ _ ≫ 𝒩.succ) ≫ 𝒩.add = lift n (γ ≫ 𝒩.succ) ≫ 𝒩.add := by
    intro T n γ
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  have hg : ∀ {T : C} (n γ : T ⟶ 𝒩.N),
      lift n γ ≫ 𝒩.add ≫ 𝒩.succ = (lift n γ ≫ 𝒩.add) ≫ 𝒩.succ :=
    fun _ _ => (Category.assoc ..).symm
  have k := 𝒩.induction_eq (Γ := 𝒩.N) (f := lift (fst _ _) (snd _ _ ≫ 𝒩.succ) ≫ 𝒩.add)
    (g := 𝒩.add ≫ 𝒩.succ)
    (fun T γ => by rw [hf, hg, zero_add, zero_add])
    (fun T n γ h => by rw [hf, hg, succ_add, succ_add, ← hf, h, hg])
    d x
  rwa [hf, hg] at k

theorem add_comm (d x : T ⟶ 𝒩.N) : lift d x ≫ 𝒩.add = lift x d ≫ 𝒩.add := by
  have hg : ∀ {T : C} (n γ : T ⟶ 𝒩.N),
      lift n γ ≫ lift (snd _ _) (fst _ _) ≫ 𝒩.add = lift γ n ≫ 𝒩.add := by
    intro T n γ
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
  have k := 𝒩.induction_eq (Γ := 𝒩.N) (f := 𝒩.add) (g := lift (snd _ _) (fst _ _) ≫ 𝒩.add)
    (fun T γ => by rw [hg, zero_add, add_zero])
    (fun T n γ h => by rw [hg, succ_add, add_succ, h, hg])
    d x
  rwa [hg] at k

/-! ## The strict order -/

/-- The strict order `i < k ⇔ ∃d. d + (i + 1) = k`, in the variables `(i, k)`. -/
def lt : Subobject (𝒩.N ⊗ 𝒩.N) :=
  existsOn 𝒩.N (pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ 𝒩.succ) ≫ 𝒩.add)
    (snd _ _ ≫ snd _ _)) (graph (𝟙 𝒩.N)))

theorem factors_lt (i k : T ⟶ 𝒩.N) :
    𝒩.lt.Factors (lift i k) ↔ Locally T (fun S e => ∃ d : S ⟶ 𝒩.N,
      lift d (e ≫ i ≫ 𝒩.succ) ≫ 𝒩.add = e ≫ k) := by
  rw [lt, holds_existsOn]
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_fst_assoc,
    lift_snd, factors_graph_id, Category.assoc]

theorem lt_succ_self (k : T ⟶ 𝒩.N) : 𝒩.lt.Factors (lift k (k ≫ 𝒩.succ)) :=
  (𝒩.factors_lt _ _).mpr (Locally.here ⟨𝒩.zeroAt T, by rw [zero_add]⟩)

theorem lt_succ_of_lt {i k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i k)) :
    𝒩.lt.Factors (lift i (k ≫ 𝒩.succ)) :=
  (𝒩.factors_lt _ _).mpr (((𝒩.factors_lt i k).mp h).map fun S e ⟨d, hd⟩ =>
    ⟨d ≫ 𝒩.succ, by rw [succ_add, hd, Category.assoc]⟩)

variable (ρ) in
/-- `d + (x + 1) ≠ x`. -/
theorem degenerate_of_add_succ_eq (d x : T ⟶ 𝒩.N) (h : lift d (x ≫ 𝒩.succ) ≫ 𝒩.add = x) :
    Truth.Degenerate ρ T := by
  let f : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N := lift (snd _ _) (fst _ _ ≫ 𝒩.succ) ≫ 𝒩.add
  have hf : ∀ {T : C} (n γ : T ⟶ 𝒩.N), lift n γ ≫ f = lift γ (n ≫ 𝒩.succ) ≫ 𝒩.add := by
    intro T n γ
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]
  have hE : ∀ {T : C} (n γ : T ⟶ 𝒩.N), (pull (lift f (fst _ _)) (graph (𝟙 𝒩.N))).Factors
      (lift n γ) ↔ lift γ (n ≫ 𝒩.succ) ≫ 𝒩.add = n := by
    intro T n γ
    rw [holds_pull, comp_lift, factors_graph_id, hf, lift_fst]
  have hF : ∀ {T : C} (n γ : T ⟶ 𝒩.N),
      (Truth.falsum ρ (𝒩.N ⊗ 𝒩.N)).Factors (lift n γ) ↔ Truth.Degenerate ρ T :=
    fun n γ => Truth.holds_falsum ρ (lift n γ)
  refine (hF x d).mp (𝒩.induction_imp ρ _ _ (fun T γ hγ => ?_) (fun T n γ ih hn => ?_) x d
    ((hE x d).mpr h))
  · rw [hE, add_succ, add_zero] at hγ
    exact (hF _ γ).mpr (𝒩.degenerate_of_zero_eq_succ ρ hγ.symm)
  · rw [hE, add_succ] at hn
    have k := ih (𝟙 T) ((hE _ _).mpr (by
      simpa only [Category.id_comp] using (cancel_mono 𝒩.succ).mp hn))
    rw [hF] at k ⊢
    simpa only [Category.id_comp] using k

variable (ρ) in
/-- **`<` is irreflexive**: `k < k` makes the context degenerate. -/
theorem degenerate_of_lt_self {k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift k k)) :
    Truth.Degenerate ρ T :=
  ApproximationPresentation.degenerate_of_locally (((𝒩.factors_lt k k).mp h).map
    fun S e ⟨d, hd⟩ => 𝒩.degenerate_of_add_succ_eq ρ d (e ≫ k) (by rwa [Category.assoc]))

end NumeralObject

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

/-! ## The chain of graphs `g_k` -/

section Chain

variable (ρ) in
/-- The step `(k, A) ↦ (k + 1, A ∪ {(k, k)})`. -/
def chainStep :
    𝒩.N ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⟶ 𝒩.N ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  lift (fst _ _ ≫ 𝒩.succ) (lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ adjoin ρ _)

variable (ρ) in
/-- `k ↦ (k, g_k)`, by iteration from `(0, ∅)`. -/
def chain : 𝒩.N ⊗ 𝟙_ C ⟶ 𝒩.N ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  𝒩.iter (lift 𝒩.zero (FinitePower.empty ρ _)) (chainStep ρ 𝒩)

@[reassoc] theorem chain_zero (γ : T ⟶ 𝟙_ C) :
    lift (𝒩.zeroAt T) γ ≫ chain ρ 𝒩 = γ ≫ lift 𝒩.zero (FinitePower.empty ρ _) :=
  NumeralObject.iter_zero ..

@[reassoc] theorem chain_succ (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝟙_ C) :
    lift (n ≫ 𝒩.succ) γ ≫ chain ρ 𝒩 = lift n γ ≫ chain ρ 𝒩 ≫ chainStep ρ 𝒩 :=
  NumeralObject.iter_succ ..

@[reassoc] theorem chainStep_fst : chainStep ρ 𝒩 ≫ fst _ _ = fst _ _ ≫ 𝒩.succ := lift_fst ..

@[reassoc] theorem chainStep_snd : chainStep ρ 𝒩 ≫ snd _ _ =
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ adjoin ρ _ := lift_snd ..

@[reassoc] theorem chain_fst (k : T ⟶ 𝒩.N) : lift k (toUnit T) ≫ chain ρ 𝒩 ≫ fst _ _ = k := by
  have k' := 𝒩.induction_eq (Γ := 𝟙_ C) (f := chain ρ 𝒩 ≫ fst _ _) (g := fst _ _)
    (fun T γ => by rw [chain_zero_assoc, lift_fst, lift_fst, toUnit_unique γ (toUnit T)])
    (fun T n γ h => by
      rw [chain_succ_assoc, chainStep_fst, reassoc_of% h, lift_fst_assoc, lift_fst])
    k (toUnit T)
  rwa [lift_fst] at k'

variable (ρ) in
/-- The code of `g_k = {(i, i) | i < k}`. -/
def stage : 𝒩.N ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) := lift (𝟙 _) (toUnit _) ≫ chain ρ 𝒩 ≫ snd _ _

theorem comp_stage (k : T ⟶ 𝒩.N) :
    k ≫ stage ρ 𝒩 = lift k (toUnit T) ≫ chain ρ 𝒩 ≫ snd _ _ := by
  rw [stage, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit]

/-- `g_0 = ∅`. -/
theorem stage_zero : 𝒩.zeroAt T ≫ stage ρ 𝒩 = toUnit T ≫ FinitePower.empty ρ _ := by
  rw [comp_stage, chain_zero_assoc, lift_snd]

/-- `g_{k+1} = g_k ∪ {(k, k)}`. -/
theorem stage_succ (k : T ⟶ 𝒩.N) :
    (k ≫ 𝒩.succ) ≫ stage ρ 𝒩 = lift (k ≫ stage ρ 𝒩) (lift k k) ≫ adjoin ρ _ := by
  rw [comp_stage, chain_succ_assoc, chainStep_snd, comp_stage, comp_lift_assoc, comp_lift_assoc,
    comp_lift, comp_lift, chain_fst]

theorem stage_finite (k : T ⟶ 𝒩.N) : (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors (k ≫ stage ρ 𝒩) := by
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (γ : T ⟶ 𝟙_ C),
      (pull (fst _ _ ≫ stage ρ 𝒩) (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩)).Factors (lift n γ) ↔
        (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors (n ≫ stage ρ 𝒩) := by
    intro T n γ
    rw [holds_pull, lift_fst_assoc]
  exact (hA k (toUnit T)).mp (𝒩.induction _
    (fun T γ => (hA _ γ).mpr (by rw [stage_zero]; exact empty_finite 𝒩 T))
    (fun T n γ h => (hA _ γ).mpr (by
      rw [stage_succ]
      exact adjoin_finite 𝒩 ((hA n γ).mp h) _))
    k (toUnit T))

theorem stage_mono (k : T ⟶ 𝒩.N) {p : T ⟶ 𝒩.N ⊗ 𝒩.N} (h : Mem ρ p (k ≫ stage ρ 𝒩)) :
    Mem ρ p ((k ≫ 𝒩.succ) ≫ stage ρ 𝒩) := by
  rw [stage_succ]
  exact mem_adjoin_of_mem _ h

/-- `(k, k) ∈ g_{k+1}`. -/
theorem self_mem_stage (k : T ⟶ 𝒩.N) : Mem ρ (lift k k) ((k ≫ 𝒩.succ) ≫ stage ρ 𝒩) := by
  rw [stage_succ]
  exact mem_adjoin_self _ _

/-- **The members of `g_k` are the pairs `(i, i)` with `i < k`.** -/
theorem stage_mem {k : T ⟶ 𝒩.N} {p : T ⟶ 𝒩.N ⊗ 𝒩.N} (h : Mem ρ p (k ≫ stage ρ 𝒩)) :
    p ≫ fst _ _ = p ≫ snd _ _ ∧ 𝒩.lt.Factors (lift (p ≫ fst _ _) k) := by
  let Q : Subobject (𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N)) :=
    pull (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)) (InternalLogic.graph (𝟙 𝒩.N)) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) 𝒩.lt
  have hQ : ∀ {S : C} (k : S ⟶ 𝒩.N) (p : S ⟶ 𝒩.N ⊗ 𝒩.N), Q.Factors (lift k p) ↔
      p ≫ fst _ _ = p ≫ snd _ _ ∧ 𝒩.lt.Factors (lift (p ≫ fst _ _) k) := by
    intro S k p
    simp only [Q, holds_inf, holds_pull, comp_lift, lift_snd_assoc, lift_fst, factors_graph_id]
  let M : Subobject (𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N)) :=
    pull (lift (snd _ _) (fst _ _ ≫ stage ρ 𝒩)) (Family.universal ρ _)
  have hM : ∀ {S : C} (k : S ⟶ 𝒩.N) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      M.Factors (lift k p) ↔ Mem ρ p (k ≫ stage ρ 𝒩) := by
    intro S k p
    simp only [M, holds_pull, comp_lift, lift_snd, lift_fst_assoc]
  refine (hQ k p).mp (𝒩.induction_imp ρ M Q (fun S p hp => ?_) (fun S n p ih hp => ?_) k p
    ((hM k p).mpr h))
  · rw [hM, stage_zero, mem_empty] at hp
    exact hp.factors _ _
  · rw [hM, stage_succ] at hp
    have k := mem_adjoin_cases hp (pull (lift (n ≫ 𝒩.succ) p) Q) (fun W d hd => ?_)
      (fun W d hd => ?_)
    · simpa only [holds_pull, Category.id_comp] using k
    · rw [holds_pull, comp_lift, hQ]
      have k := (hQ _ _).mp (ih d ((hM _ _).mpr (by simpa only [Category.assoc] using hd)))
      exact ⟨k.1, by simpa only [Category.assoc] using 𝒩.lt_succ_of_lt k.2⟩
    · rw [holds_pull, comp_lift, hQ]
      have h₁ : (d ≫ p) ≫ fst _ _ = d ≫ n := by
        rw [hd, comp_lift, lift_fst]
      have h₂ : (d ≫ p) ≫ snd _ _ = d ≫ n := by
        rw [hd, comp_lift, lift_snd]
      refine ⟨by rw [h₁, h₂], ?_⟩
      rw [h₁]
      simpa only [Category.assoc] using 𝒩.lt_succ_self (d ≫ n)

theorem stage_functional (k : T ⟶ 𝒩.N) : IsFunctional ρ 𝒩 (k ≫ stage ρ 𝒩) := by
  intro S e p q hp hq hpq
  have hp' := stage_mem 𝒩 (k := e ≫ k) (by simpa only [Category.assoc] using hp)
  have hq' := stage_mem 𝒩 (k := e ≫ k) (by simpa only [Category.assoc] using hq)
  rw [← hq'.1, hpq, hp'.1]

variable (ρ) in
/-- **The finite graph `g_k`** of the identity on the initial segment below `k`. -/
def chainGraph : 𝒩.N ⟶ (FiniteGraph.obj ρ 𝒩).carrier :=
  ofCode 𝒩 (A := stage ρ 𝒩)
    (by simpa only [Category.id_comp] using stage_finite (ρ := ρ) 𝒩 (𝟙 𝒩.N))
    (by simpa only [Category.id_comp] using stage_functional (ρ := ρ) 𝒩 (𝟙 𝒩.N))

@[reassoc (attr := simp)] theorem chainGraph_code : chainGraph ρ 𝒩 ≫ code ρ 𝒩 = stage ρ 𝒩 :=
  ofCode_code ..

theorem chainGraph_le_succ (k : T ⟶ 𝒩.N) :
    (FiniteGraph.obj ρ 𝒩).relates (k ≫ chainGraph ρ 𝒩) ((k ≫ 𝒩.succ) ≫ chainGraph ρ 𝒩) :=
  (relates_iff 𝒩 _ _).mpr fun S e p hp => by
    simp only [Category.assoc, chainGraph_code] at hp ⊢
    have k := stage_mono 𝒩 (e ≫ k) (by simpa only [Category.assoc] using hp)
    simpa only [Category.assoc] using k

/-- **The graphs increase**: `g_x ⊆ g_{d + x}`. -/
theorem chainGraph_le_add (d x : T ⟶ 𝒩.N) :
    (FiniteGraph.obj ρ 𝒩).relates (x ≫ chainGraph ρ 𝒩) ((lift d x ≫ 𝒩.add) ≫ chainGraph ρ 𝒩) := by
  let A : Subobject (𝒩.N ⊗ 𝒩.N) :=
    pull (lift (snd _ _ ≫ chainGraph ρ 𝒩) (𝒩.add ≫ chainGraph ρ 𝒩)) (FiniteGraph.obj ρ 𝒩).matrix
  have hA : ∀ {S : C} (d x : S ⟶ 𝒩.N), A.Factors (lift d x) ↔
      (FiniteGraph.obj ρ 𝒩).relates (x ≫ chainGraph ρ 𝒩)
        ((lift d x ≫ 𝒩.add) ≫ chainGraph ρ 𝒩) := by
    intro S d x
    simp only [A, holds_pull, comp_lift, lift_snd_assoc, Category.assoc]
  exact (hA d x).mp (𝒩.induction A
    (fun S x => (hA _ x).mpr (by rw [NumeralObject.zero_add]; exact OmegaCat.refl _ _))
    (fun S n x h => (hA _ x).mpr (by
      rw [NumeralObject.succ_add]
      exact (FiniteGraph.obj ρ 𝒩).trans ((hA n x).mp h) (chainGraph_le_succ 𝒩 _)))
    d x)

end Chain

/-! ## Graphs of ideals -/

/-- Graphs grow with the order of `F`. -/
theorem graph_mono {I J : T ⟶ carrier ρ 𝒩} (hIJ : (pres ρ 𝒩).rounded.relates I J)
    {p : T ⟶ 𝒩.N ⊗ 𝒩.N} (hp : Mem ρ p (I ≫ graph ρ 𝒩)) : Mem ρ p (J ≫ graph ρ 𝒩) := by
  rw [mem_graph] at hp ⊢
  exact hp.map fun S e ⟨g, hg, hpg⟩ =>
    ⟨g, ((pres ρ 𝒩).rounded_relates I J).mp hIJ e g hg, hpg⟩

/-- Membership in a code is local. -/
theorem mem_of_locally {X : C} {p : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X}
    (h : Locally T (fun _ e => Mem ρ (e ≫ p) (e ≫ A))) : Mem ρ p A := by
  apply (locally_holds_iff _ _).mp
  refine h.map fun _ e he => ?_
  rw [comp_lift]
  exact he

/-- **The graph of a principal ideal** `↓g` is `g`. -/
theorem mem_graph_basic (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    Mem ρ p ((g ≫ (pres ρ 𝒩).basic.arrow) ≫ graph ρ 𝒩) ↔ Mem ρ p (g ≫ code ρ 𝒩) := by
  rw [mem_graph]
  constructor
  · refine fun h => mem_of_locally (h.map fun S e ⟨g', hg', hp⟩ => ?_)
    rw [← Category.assoc, ApproximationPresentation.mem_basic] at hg'
    have k := (relates_iff 𝒩 _ _).mp ((Ideal.mem_yoneda _ g' (e ≫ g)).mp hg') (𝟙 S) (e ≫ p)
      (by rwa [Category.id_comp])
    simpa only [Category.id_comp, Category.assoc] using k
  · intro h
    refine Locally.here ⟨g, ?_, by rwa [Category.id_comp]⟩
    rw [Category.id_comp, ApproximationPresentation.mem_basic]
    exact (Ideal.mem_yoneda _ g g).mpr (OmegaCat.refl _ _)

/-- Below `↓g`, the graph lies in `g`. -/
theorem mem_code_of_le {J : T ⟶ carrier ρ 𝒩} {g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier}
    (hJ : (pres ρ 𝒩).rounded.relates J (g ≫ (pres ρ 𝒩).basic.arrow)) {p : T ⟶ 𝒩.N ⊗ 𝒩.N}
    (hp : Mem ρ p (J ≫ graph ρ 𝒩)) : Mem ρ p (g ≫ code ρ 𝒩) :=
  (mem_graph_basic 𝒩 g p).mp (graph_mono 𝒩 hJ hp)

/-- **Elements of `F` are determined by their graphs** (Proposition 30.1). -/
theorem ext_graph {I J : T ⟶ carrier ρ 𝒩}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p ((e ≫ I) ≫ graph ρ 𝒩) ↔ Mem ρ p ((e ≫ J) ≫ graph ρ 𝒩)) : I = J := by
  refine ApproximationPresentation.rounded_ext (R := pres ρ 𝒩) fun S e b => ?_
  rw [mem_iff_le_graph, mem_iff_le_graph]
  refine forall_congr' fun S' => forall_congr' fun e' => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  have k := h (e' ≫ e) p
  simpa only [Category.assoc] using k

/-! ## The chain of principal ideals -/

section ChainIdeal

variable (ρ) in
/-- The principal ideals `↓g_k`. -/
abbrev chainPoint : 𝒩.N ⟶ carrier ρ 𝒩 := chainGraph ρ 𝒩 ≫ (pres ρ 𝒩).basic.arrow

/-- **`↓g_k` is an increasing chain**: `↓g_x ≤ ↓g_{d + x}`. -/
theorem chainPoint_le_add (d x : T ⟶ 𝒩.N) :
    (pres ρ 𝒩).rounded.relates (x ≫ chainPoint ρ 𝒩) ((lift d x ≫ 𝒩.add) ≫ chainPoint ρ 𝒩) := by
  have k := OmegaFunctor.map_rel (pres ρ 𝒩).basic (chainGraph_le_add 𝒩 d x)
  simpa only [Category.assoc] using k

theorem chainPoint_le_add' (d x : T ⟶ 𝒩.N) :
    (pres ρ 𝒩).rounded.relates (d ≫ chainPoint ρ 𝒩) ((lift d x ≫ 𝒩.add) ≫ chainPoint ρ 𝒩) := by
  rw [NumeralObject.add_comm]
  exact chainPoint_le_add 𝒩 x d

/-- `J ≤ ↓g_k`, in the variables `(k, J)`. -/
private def belowFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject (𝒩.N ⊗ carrier ρ 𝒩) :=
  pull (lift (snd _ _) (fst _ _ ≫ chainPoint ρ 𝒩)) (pres ρ 𝒩).rounded.matrix

variable (ρ) in
/-- `∃k. J ≤ ↓g_k`. -/
def chainLocus : Subobject (carrier ρ 𝒩) := existsOn 𝒩.N (belowFamily ρ 𝒩)

theorem factors_chainLocus (J : T ⟶ carrier ρ 𝒩) :
    (chainLocus ρ 𝒩).Factors J ↔ Locally T (fun S e => ∃ k : S ⟶ 𝒩.N,
      (pres ρ 𝒩).rounded.relates (e ≫ J) (k ≫ chainPoint ρ 𝒩)) := by
  rw [chainLocus, holds_existsOn]
  simp only [belowFamily, holds_pull, comp_lift, lift_snd, lift_fst_assoc]

private def chainFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject (carrier ρ 𝒩 ⊗ 𝟙_ C) :=
  pull (fst _ _) (chainLocus ρ 𝒩)

private theorem holds_chainFamily (J : T ⟶ carrier ρ 𝒩) (j : T ⟶ 𝟙_ C) :
    Family.Holds (chainFamily ρ 𝒩) J j ↔ (chainLocus ρ 𝒩).Factors J := by
  rw [Family.Holds, chainFamily, holds_pull, lift_fst]

private theorem chainFamily_isIdeal : Ideal.IsIdeal (pres ρ 𝒩).rounded (chainFamily ρ 𝒩) where
  lower {T} j {a b} hab hb := by
    rw [holds_chainFamily, factors_chainLocus] at hb ⊢
    exact hb.map fun S e ⟨k, hk⟩ =>
      ⟨k, (pres ρ 𝒩).rounded.trans ((pres ρ 𝒩).rounded.reindex e hab) hk⟩
  inhabited {T} j := Locally.here ⟨𝒩.zeroAt T ≫ chainPoint ρ 𝒩, by
    rw [holds_chainFamily, factors_chainLocus]
    exact Locally.here ⟨𝒩.zeroAt T, by rw [Category.id_comp]; exact OmegaCat.refl _ _⟩⟩
  directed {T} j {a b} ha hb := by
    rw [holds_chainFamily] at ha hb
    rw [factors_chainLocus] at ha
    refine ha.bind fun S e ⟨k₁, hk₁⟩ => ?_
    refine ((factors_chainLocus 𝒩 (e ≫ b)).mp (holds_precomp hb e)).map
      fun V d ⟨k₂, hk₂⟩ => ⟨(lift (d ≫ k₁) k₂ ≫ 𝒩.add) ≫ chainPoint ρ 𝒩, ?_, ?_, ?_⟩
    · rw [holds_chainFamily, factors_chainLocus]
      exact Locally.here ⟨lift (d ≫ k₁) k₂ ≫ 𝒩.add, by
        rw [Category.id_comp]; exact OmegaCat.refl _ _⟩
    · have k := (pres ρ 𝒩).rounded.reindex d hk₁
      rw [Category.assoc]
      refine (pres ρ 𝒩).rounded.trans k ?_
      have k' := chainPoint_le_add' (ρ := ρ) 𝒩 (d ≫ k₁) k₂
      simpa only [Category.assoc] using k'
    · rw [Category.assoc]
      exact (pres ρ 𝒩).rounded.trans hk₂ (chainPoint_le_add (ρ := ρ) 𝒩 (d ≫ k₁) k₂)

variable (ρ) in
/-- **The chain `↓g_k`** as an ideal of `F`: `K = {J | ∃k. J ≤ ↓g_k}`. -/
def chainIdeal : 𝟙_ C ⟶ (Ideal.obj (pres ρ 𝒩).rounded).carrier :=
  Ideal.encode _ (chainFamily ρ 𝒩) (chainFamily_isIdeal 𝒩)

theorem mem_chainIdeal (J : T ⟶ carrier ρ 𝒩) (e : T ⟶ 𝟙_ C) :
    Ideal.Mem (pres ρ 𝒩).rounded J (e ≫ chainIdeal ρ 𝒩) ↔ (chainLocus ρ 𝒩).Factors J := by
  rw [chainIdeal, Ideal.mem_encode, holds_chainFamily]

theorem chainPoint_mem (k : T ⟶ 𝒩.N) (e : T ⟶ 𝟙_ C) :
    Ideal.Mem (pres ρ 𝒩).rounded (k ≫ chainPoint ρ 𝒩) (e ≫ chainIdeal ρ 𝒩) := by
  rw [mem_chainIdeal, factors_chainLocus]
  exact Locally.here ⟨k, by rw [Category.id_comp]; exact OmegaCat.refl _ _⟩

variable (ρ) in
/-- The supremum `⋁_k ↓g_k` in `F`. -/
abbrev chainSup : 𝟙_ C ⟶ carrier ρ 𝒩 := chainIdeal ρ 𝒩 ≫ (pres ρ 𝒩).sup.arrow

/-- **The graph of the supremum of the chain is the diagonal.** -/
theorem mem_graph_chainSup (e : T ⟶ 𝟙_ C) (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    Mem ρ p ((e ≫ chainSup ρ 𝒩) ≫ graph ρ 𝒩) ↔ p ≫ fst _ _ = p ≫ snd _ _ := by
  have hs := mem_graph_sup 𝒩 (e ≫ chainIdeal ρ 𝒩) p
  simp only [Category.assoc] at hs ⊢
  rw [hs]
  constructor
  · refine fun h => eq_of_locally (h.bind fun S d ⟨I, hI, hp⟩ => ?_)
    rw [← Category.assoc, mem_chainIdeal, factors_chainLocus] at hI
    refine hI.map fun V d' ⟨k, hk⟩ => ?_
    have k₁ := mem_code_of_le 𝒩 (g := k ≫ chainGraph ρ 𝒩) (p := d' ≫ d ≫ p)
      (by simpa only [Category.assoc] using hk)
      (by simpa only [Category.assoc] using hp.reindex d')
    rw [Category.assoc, chainGraph_code] at k₁
    have k₂ := (stage_mem 𝒩 k₁).1
    simpa only [Category.assoc] using k₂
  · intro h
    refine Locally.here ⟨(p ≫ fst _ _ ≫ 𝒩.succ) ≫ chainPoint ρ 𝒩, ?_, ?_⟩
    · have k := chainPoint_mem (ρ := ρ) 𝒩 (p ≫ fst _ _ ≫ 𝒩.succ) (𝟙 T ≫ e)
      simpa only [Category.assoc] using k
    · have hp : p = lift (p ≫ fst _ _) (p ≫ fst _ _) := by
        conv_lhs => rw [← lift_comp_fst_snd p]
        rw [← h]
      have k₀ := self_mem_stage (ρ := ρ) 𝒩 (p ≫ fst _ _)
      rw [← hp] at k₀
      have k := (mem_graph_basic 𝒩 ((p ≫ fst _ _ ≫ 𝒩.succ) ≫ chainGraph ρ 𝒩) (𝟙 T ≫ p)).mpr (by
        rw [Category.id_comp, Category.assoc, chainGraph_code]
        simpa only [Category.assoc] using k₀)
      simpa only [Category.assoc] using k

end ChainIdeal

/-! ## Totality -/

section Totality

variable (ρ) in
/-- `Tot(I) ⇔ ∀n ∃m. (n, m) ∈ R_I`. -/
def totalLocus : Subobject (carrier ρ 𝒩) :=
  forallOn ρ 𝒩.N (existsOn 𝒩.N (pull (lift (lift (snd _ _ ≫ fst _ _) (fst _ _))
    (snd _ _ ≫ snd _ _ ≫ graph ρ 𝒩)) (Family.universal ρ (𝒩.N ⊗ 𝒩.N))))

theorem factors_totalLocus (I : T ⟶ carrier ρ 𝒩) :
    (totalLocus ρ 𝒩).Factors I ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      Locally S (fun V d => ∃ m : V ⟶ 𝒩.N, Mem ρ (lift (d ≫ n) m) (d ≫ e ≫ I ≫ graph ρ 𝒩)) := by
  rw [totalLocus, holds_forallOn]
  simp only [holds_existsOn, holds_pull, comp_lift, lift_fst, lift_snd_assoc, Category.assoc]

private def totalFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject (carrier ρ 𝒩 ⊗ 𝟙_ C) :=
  pull (fst _ _) (totalLocus ρ 𝒩)

private theorem holds_totalFamily (I : T ⟶ carrier ρ 𝒩) (j : T ⟶ 𝟙_ C) :
    Family.Holds (totalFamily ρ 𝒩) I j ↔ (totalLocus ρ 𝒩).Factors I := by
  rw [Family.Holds, totalFamily, holds_pull, lift_fst]

variable (ρ) in
/-- **Totality** `Tot`, an upper predicate on `F`. -/
def totality : 𝟙_ C ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier :=
  Upper.encode _ (totalFamily ρ 𝒩) (fun T j I J hIJ hI => by
    rw [holds_totalFamily, factors_totalLocus] at hI ⊢
    intro S e n
    refine (hI e n).map fun V d ⟨m, hm⟩ => ⟨m, ?_⟩
    have k := graph_mono 𝒩 ((pres ρ 𝒩).rounded.reindex (d ≫ e) hIJ) (p := lift (d ≫ n) m)
      (by simpa only [Category.assoc] using hm)
    simpa only [Category.assoc] using k)

theorem mem_totality (I : T ⟶ carrier ρ 𝒩) (e : T ⟶ 𝟙_ C) :
    Upper.Mem (pres ρ 𝒩).rounded I (e ≫ totality ρ 𝒩) ↔ (totalLocus ρ 𝒩).Factors I := by
  rw [totality, Upper.mem_encode, holds_totalFamily]

/-- **The supremum of the chain is total.** -/
theorem total_chainSup : (totalLocus ρ 𝒩).Factors (chainSup ρ 𝒩) := by
  rw [factors_totalLocus]
  intro S e n
  refine Locally.here ⟨n, ?_⟩
  have k := (mem_graph_chainSup (ρ := ρ) 𝒩 (𝟙 S ≫ e) (lift (𝟙 S ≫ n) n)).mpr
    (by rw [lift_fst, lift_snd, Category.id_comp])
  simpa only [Category.assoc] using k

/-- **No member of the chain is total**: `g_k` is undefined at `k`, so a total `J ≤ ↓g_k`
makes the context degenerate. -/
theorem degenerate_of_total_le {J : T ⟶ carrier ρ 𝒩} {k : T ⟶ 𝒩.N}
    (hJ : (pres ρ 𝒩).rounded.relates J (k ≫ chainPoint ρ 𝒩))
    (hT : (totalLocus ρ 𝒩).Factors J) : Truth.Degenerate ρ T := by
  rw [factors_totalLocus] at hT
  refine ApproximationPresentation.degenerate_of_locally ((hT (𝟙 T) k).map fun V d ⟨m, hm⟩ => ?_)
  have k₁ := mem_code_of_le 𝒩 (g := (d ≫ k) ≫ chainGraph ρ 𝒩) (p := lift (d ≫ k) m)
    (by simpa only [Category.assoc] using (pres ρ 𝒩).rounded.reindex d hJ)
    (by simpa only [Category.id_comp, Category.assoc] using hm)
  rw [Category.assoc, chainGraph_code] at k₁
  have k₂ := (stage_mem 𝒩 k₁).2
  rw [lift_fst] at k₂
  exact 𝒩.degenerate_of_lt_self ρ k₂

/-- **Example 30.3: totality is not Scott open.** If it were, the context would be degenerate:
the total supremum `⋁_k ↓g_k` would force a total member `↓g_k` of the chain. -/
theorem not_isScott_totality (h : Upper.IsScott (pres ρ 𝒩).completion (totality ρ 𝒩)) :
    Truth.Degenerate ρ (𝟙_ C) := by
  have hO := ((Upper.isScott_iff_isOpen _ _).mp h).inaccessible (𝟙 (𝟙_ C)) (chainIdeal ρ 𝒩)
    (by
      rw [Family.holds_changeParam]
      exact (mem_totality 𝒩 _ _).mpr (total_chainSup 𝒩))
  refine ApproximationPresentation.degenerate_of_locally (hO.map fun V e ⟨J, hJ, hJT⟩ => ?_)
  rw [Family.holds_changeParam] at hJT
  have hJT' := (mem_totality (ρ := ρ) 𝒩 J (e ≫ 𝟙 _)).mp hJT
  have hJ' := (factors_chainLocus 𝒩 J).mp ((mem_chainIdeal (ρ := ρ) 𝒩 J e).mp hJ)
  exact ApproximationPresentation.degenerate_of_locally (hJ'.map fun W d ⟨k, hk⟩ =>
    degenerate_of_total_le 𝒩 hk (holds_precomp hJT' d))

/-- **Example 30.3: totality does not belong to `O_F`.** The observations of `F` are Scott open. -/
theorem totality_not_mem_obs (hD : IsDominance ρ σ)
    (h : (observed σ 𝒩 hD).obs.Factors (totality ρ 𝒩)) : Truth.Degenerate ρ (𝟙_ C) :=
  not_isScott_totality 𝒩 ((observed σ 𝒩 hD).scott _ h)

end Totality

/-! ## The supremum is the total identity function -/

section Identity

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **The supremum of the chain `↓g_k` is the total identity function** `idPoint`. -/
theorem chainSup_eq_idPoint :
    chainSup ρ 𝒩 = (idPoint σ 𝒩 hD hbot hN).map.f.arrow := by
  refine ext_graph 𝒩 fun S e p => ?_
  rw [mem_graph_chainSup, toUnit_unique e (toUnit S), ← lift_comp_fst_snd p,
    mem_graph_idPoint, lift_fst, lift_snd]

end Identity

end FunctionObject

end EffectiveDomainTheory
