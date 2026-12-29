import EffectiveDomainTheory.PartialFunctions.Guarded.FirstEntry
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedRecursion
import EffectiveDomainTheory.PartialFunctions.Guarded.Realization

/-!
# Guarded recursion on histories (§36, the guarded term for finite returns)

Let `M` be a poset with a least point `⊥`, and let `F` be a monotone map `M → M`, with parameters
in `X`.

* **`σ_M : ▷Hist M → Hist M`** prepends `⊥` (`InverseDiagram.prepend`).
* **The guarded term** (`InverseDiagram.guardedTerm`) is the unique solution of
  `a = σ_M (▷Hist F)(next a)` (`InverseDiagram.guardedTerm_equation`,
  `InverseDiagram.guardedTerm_unique`).
* **Its unfolding** (`InverseDiagram.term_guardedHistory_zero`,
  `InverseDiagram.term_guardedHistory_succ`): the complete history of the guarded term has the terms
  `a₀ = ⊥` and `a_{n+1} = F(a_n)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {M : OmegaCat ρ}

namespace InverseDiagram

/-! ## Prepending the least element -/

section Prepend

variable {b : 𝟙_ C ⟶ M.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ M.carrier), M.relates (toUnit T ≫ b) a)

/-- The prefix `(⊥, x₀, …, x_n)`. -/
def consLeast (w : T ⟶ 𝒩.Prefix M) : T ⟶ 𝒩.Prefix M :=
  aboveAt w (toUnit T ≫ b) (hb _) ≫ cons 𝒩 M

theorem consLeast_len (w : T ⟶ 𝒩.Prefix M) :
    consLeast hb w ≫ 𝒩.len M = (w ≫ 𝒩.len M) ≫ 𝒩.succ := by
  rw [consLeast, cons_len, ← abovePrefix_len, ← Category.assoc, aboveAt_prefix]

theorem consLeast_head (w : T ⟶ 𝒩.Prefix M) : headOf (consLeast hb w) = toUnit T ≫ b := by
  rw [consLeast, cons_head, aboveAt_base]

theorem consLeast_succ (w : T ⟶ 𝒩.Prefix M) (i : T ⟶ 𝒩.N) :
    entry (consLeast hb w) (i ≫ 𝒩.succ) = entry w i := by
  rw [consLeast, cons_succ, aboveAt_prefix]

theorem comp_consLeast (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix M) :
    e ≫ consLeast hb w = consLeast hb (e ≫ w) := by
  refine prefix_ext_cons ?_ ?_ fun U d i _ => ?_
  · rw [Category.assoc, consLeast_len, consLeast_len, Category.assoc, Category.assoc,
      Category.assoc]
  · rw [← comp_headOf, consLeast_head, consLeast_head, ← Category.assoc, toUnit_unique (e ≫ _)]
  · have key : ∀ {V : C} (d : V ⟶ T) (i : V ⟶ 𝒩.N),
        entry (d ≫ consLeast hb w) (i ≫ 𝒩.succ) = entry (d ≫ w) i := fun d i => by
      rw [consLeast, ← Category.assoc, cons_succ, Category.assoc, aboveAt_prefix]
    have key' : ∀ {V : C} (d : V ⟶ S) (i : V ⟶ 𝒩.N),
        entry (d ≫ consLeast hb (e ≫ w)) (i ≫ 𝒩.succ) = entry (d ≫ e ≫ w) i := fun d i => by
      rw [consLeast, ← Category.assoc, cons_succ, Category.assoc, aboveAt_prefix]
    rw [key', ← Category.assoc, key, Category.assoc]

/-- The last entry is unchanged. -/
theorem consLeast_last (w : T ⟶ 𝒩.Prefix M) : lastOf (consLeast hb w) = lastOf w := by
  rw [lastOf, consLeast_len, consLeast_succ, lastOf]

/-- Prepending `⊥` commutes with truncation. -/
theorem takes_consLeast {w w' : T ⟶ 𝒩.Prefix M} {k : T ⟶ 𝒩.N} (h : Takes w k w') :
    Takes (consLeast hb w) (k ≫ 𝒩.succ) (consLeast hb w') :=
  takes_cons ((above_res _ _ _).mpr ⟨by rwa [aboveAt_prefix, aboveAt_prefix], by
    rw [aboveAt_base, aboveAt_base]⟩)

variable [HasFiniteCoproducts C] (X 𝒩)

private theorem exists_prependArrow :
    ∃ f : (later ρ (historyDiagram X 𝒩 M)).total ⟶ (historyDiagram X 𝒩 M).total,
      laterZero ρ _ ≫ f = atPrefix ((toUnit X ≫ b) ≫ single 𝒩 M) (𝟙 X) ∧
        laterSucc ρ _ ≫ f = atPrefix (consLeast hb (prefixOf (𝟙 (historyDiagram X 𝒩 M).total)))
          (historyDiagram X 𝒩 M).base :=
  (later_isDisjointUnion ρ (historyDiagram X 𝒩 M)).exists_desc _ _

/-- The arrow of `σ_M`. -/
def prependArrow : (later ρ (historyDiagram X 𝒩 M)).total ⟶ (historyDiagram X 𝒩 M).total :=
  (exists_prependArrow X 𝒩 hb).choose

variable {X 𝒩}

theorem laterZero_prepend (x : T ⟶ X) : (x ≫ laterZero ρ _) ≫ prependArrow X 𝒩 hb =
    atPrefix ((toUnit T ≫ b) ≫ single 𝒩 M) x := by
  rw [Category.assoc, prependArrow, (exists_prependArrow X 𝒩 hb).choose_spec.1, comp_atPrefix,
    Category.comp_id, ← Category.assoc, ← Category.assoc, toUnit_unique (x ≫ toUnit X) (toUnit T)]

theorem laterSucc_prepend (a : T ⟶ (historyDiagram X 𝒩 M).total) :
    (a ≫ laterSucc ρ _) ≫ prependArrow X 𝒩 hb =
      atPrefix (consLeast hb (prefixOf a)) (a ≫ (historyDiagram X 𝒩 M).base) := by
  rw [Category.assoc, prependArrow, (exists_prependArrow X 𝒩 hb).choose_spec.2, comp_atPrefix,
    comp_consLeast, comp_prefixOf]
  exact congrArg (fun t => atPrefix (consLeast hb (prefixOf t)) _) (Category.comp_id a)

private theorem prepend_stage (a : T ⟶ (later ρ (historyDiagram X 𝒩 M)).total) :
    (a ≫ prependArrow X 𝒩 hb) ≫ (historyDiagram X 𝒩 M).stage =
      a ≫ (later ρ (historyDiagram X 𝒩 M)).stage := by
  refine (later_isDisjointUnion ρ (historyDiagram X 𝒩 M)).hom_ext_cases a (fun V e x hx => ?_)
    fun V e x hx => ?_
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, laterZero_prepend,
      atPrefix_stage, single_len, laterZero_stage]
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, laterSucc_prepend,
      atPrefix_stage, consLeast_len, prefixOf_len, laterSucc_stage]

private theorem prepend_base (a : T ⟶ (later ρ (historyDiagram X 𝒩 M)).total) :
    (a ≫ prependArrow X 𝒩 hb) ≫ (historyDiagram X 𝒩 M).base =
      a ≫ (later ρ (historyDiagram X 𝒩 M)).base := by
  refine (later_isDisjointUnion ρ (historyDiagram X 𝒩 M)).hom_ext_cases a (fun V e x hx => ?_)
    fun V e x hx => ?_
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, laterZero_prepend,
      atPrefix_base, laterZero_base]
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, laterSucc_prepend,
      atPrefix_base, laterSucc_base]

private theorem prepend_head (a : T ⟶ (later ρ (historyDiagram X 𝒩 M)).total) :
    headOf (prefixOf (a ≫ prependArrow X 𝒩 hb)) = toUnit T ≫ b := by
  refine (later_isDisjointUnion ρ (historyDiagram X 𝒩 M)).hom_ext_cases a (fun V e x hx => ?_)
    fun V e x hx => ?_
  · rw [comp_headOf, comp_prefixOf, ← Category.assoc, hx, laterZero_prepend, prefixOf_atPrefix,
      single_head, ← Category.assoc, toUnit_unique (e ≫ _)]
  · rw [comp_headOf, comp_prefixOf, ← Category.assoc, hx, laterSucc_prepend, prefixOf_atPrefix,
      consLeast_head, ← Category.assoc, toUnit_unique (e ≫ _)]

private theorem prepend_natural {a a' : T ⟶ (later ρ (historyDiagram X 𝒩 M)).total}
    {m : T ⟶ 𝒩.N} (h : (later ρ (historyDiagram X 𝒩 M)).Res a m a') :
    (historyDiagram X 𝒩 M).Res (a ≫ prependArrow X 𝒩 hb) m (a' ≫ prependArrow X 𝒩 hb) := by
  obtain ⟨w, hw⟩ := exists_res (A := historyDiagram X 𝒩 M) (a := a ≫ prependArrow X 𝒩 hb) (m := m)
    (by rw [prepend_stage]; exact h.le)
  suffices e : a' ≫ prependArrow X 𝒩 hb = w by rw [e]; exact hw
  refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) fun S e k hk => ?_
  · have h₁ := later_zero ρ (w := e ≫ a') (by rw [Category.assoc, h.stage, he])
    have hw' := (history_res _ _ _).mp hw
    have hl : (e ≫ prefixOf w) ≫ 𝒩.len M = 𝒩.zeroAt S := by
      rw [Category.assoc, hw'.1.len, he]
    have h₂ := eq_single hl
    rw [← comp_headOf, hw'.1.head, prepend_head] at h₂
    rw [← Category.assoc, h₁, laterZero_prepend, ← atPrefix_eta (e ≫ w), ← comp_prefixOf, h₂,
      Category.assoc e a', h.base, Category.assoc e w, hw'.2, prepend_base,
      ← Category.assoc e (toUnit T), toUnit_unique (e ≫ toUnit T) (toUnit S)]
  · have hr := h.comp e
    rw [hk] at hr
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hr.le
    obtain ⟨c, hc, -⟩ := later_succ ρ hj
    rw [hc] at hr
    obtain ⟨c', hc', hcc⟩ := later_res_succ ρ hr
    have k₀ := (history_res _ _ _).mp hc'
    have k₁ : (historyDiagram X 𝒩 M).Res ((c ≫ laterSucc ρ _) ≫ prependArrow X 𝒩 hb)
        (k ≫ 𝒩.succ) ((c' ≫ laterSucc ρ _) ≫ prependArrow X 𝒩 hb) := by
      rw [laterSucc_prepend, laterSucc_prepend, k₀.2]
      exact res_atPrefix (takes_consLeast hb k₀.1) _
    have k₂ := hw.comp e
    rw [hk, ← Category.assoc, hc] at k₂
    rw [← Category.assoc, hcc]
    exact k₁.unique k₂

variable (X 𝒩) in
/-- **`σ_M : ▷Hist M → Hist M`** prepends `⊥`. -/
def prepend : later ρ (historyDiagram X 𝒩 M) ⟶ historyDiagram X 𝒩 M where
  arrow := prependArrow X 𝒩 hb
  stage := by
    have k := prepend_stage hb (𝟙 (later ρ (historyDiagram X 𝒩 M)).total)
    rwa [Category.id_comp, Category.id_comp] at k
  base := by
    have k := prepend_base hb (𝟙 (later ρ (historyDiagram X 𝒩 M)).total)
    rwa [Category.id_comp, Category.id_comp] at k
  natural _ _ _ _ h := prepend_natural hb h

/-- At stage zero `σ_M` is the prefix `(⊥)`. -/
theorem prepend_zero (x : T ⟶ X) : (x ≫ laterZero ρ _) ≫ (prepend X 𝒩 hb).arrow =
    atPrefix ((toUnit T ≫ b) ≫ single 𝒩 M) x := laterZero_prepend hb x

/-- At stage `n + 1` the map `σ_M` sends `(x₀, …, x_n)` to `(⊥, x₀, …, x_n)`. -/
theorem prepend_succ (a : T ⟶ (historyDiagram X 𝒩 M).total) :
    (a ≫ laterSucc ρ _) ≫ (prepend X 𝒩 hb).arrow =
      atPrefix (consLeast hb (prefixOf a)) (a ≫ (historyDiagram X 𝒩 M).base) :=
  laterSucc_prepend hb a

end Prepend

/-! ## The guarded term -/

section Guarded

variable [HasFiniteCoproducts C] {b : 𝟙_ C ⟶ M.carrier}
variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ M.carrier), M.relates (toUnit T ≫ b) a)
variable (F : M.carrier ⊗ X ⟶ M.carrier) (hF : IsMonotoneOver F)

/-- The composite `▷Hist M → ▷Hist M → Hist M` of `▷Hist F` and `σ_M`. -/
def guardedStep : later ρ (historyDiagram X 𝒩 M) ⟶ historyDiagram X 𝒩 M :=
  laterMap ρ (historyMap F hF) ≫ prepend X 𝒩 hb

variable (𝒩) in
/-- **The guarded term** `a = σ_M (▷Hist F)(next a)`, a global element of `Hist M` over the
parameters. -/
def guardedTerm : constant 𝒩 (𝟙 X) ⟶ historyDiagram X 𝒩 M :=
  sharp ρ (snd _ _ ≫ guardedStep hb F hF)

theorem guardedTerm_equation :
    guardedTerm 𝒩 hb F hF ≫ next ρ _ ≫ laterMap ρ (historyMap F hF) ≫ prepend X 𝒩 hb =
      guardedTerm 𝒩 hb F hF := by
  have k := sharp_equation ρ (Z := constant 𝒩 (𝟙 X)) (snd _ _ ≫ guardedStep (𝒩 := 𝒩) hb F hF)
  rw [lift_snd_assoc, Category.assoc] at k
  exact k

/-- The guarded term is the only solution. -/
theorem guardedTerm_unique {a : constant 𝒩 (𝟙 X) ⟶ historyDiagram X 𝒩 M}
    (h : a ≫ next ρ _ ≫ laterMap ρ (historyMap F hF) ≫ prepend X 𝒩 hb = a) :
    a = guardedTerm 𝒩 hb F hF :=
  eq_sharp (by
    rw [lift_snd_assoc, Category.assoc]
    exact h)

variable (𝒩) in
/-- The complete history of the guarded term. -/
def guardedHistory : X ⟶ Complete X 𝒩 M :=
  (constantHomEquiv ρ (Over.mk (𝟙 X)) (historyDiagram X 𝒩 M) (guardedTerm 𝒩 hb F hF)).left

theorem guardedHistory_base : guardedHistory 𝒩 hb F hF ≫ familiesBase ρ _ = 𝟙 X :=
  Over.w (constantHomEquiv ρ (Over.mk (𝟙 X)) (historyDiagram X 𝒩 M) (guardedTerm 𝒩 hb F hF))

theorem upTo_guardedHistory (x : T ⟶ X) (n : T ⟶ 𝒩.N) : upTo (x ≫ guardedHistory 𝒩 hb F hF) n =
    prefixOf ((lift n x : T ⟶ 𝒩.N ⊗ X) ≫ (guardedTerm 𝒩 hb F hF).arrow) :=
  congrArg prefixOf (constantHomEquiv_at (Over.mk (𝟙 X)) (guardedTerm 𝒩 hb F hF) x n)

/-- The point of the terminal diagram at stage `n`. -/
private abbrev pointAt (n : T ⟶ 𝒩.N) (x : T ⟶ X) : T ⟶ (constant 𝒩 (𝟙 X)).total :=
  (lift n x : T ⟶ 𝒩.N ⊗ X)

private theorem guardedTerm_zero (x : T ⟶ X) :
    pointAt (𝒩.zeroAt T) x ≫ (guardedTerm 𝒩 hb F hF).arrow =
      atPrefix ((toUnit T ≫ b) ≫ single 𝒩 M) x := by
  have hx : pointAt (𝒩.zeroAt T) x ≫ (constant 𝒩 (𝟙 X)).base = x :=
    (lift_snd_assoc _ _ _).trans (Category.comp_id x)
  rw [guardedTerm, sharp_zero ρ _ (z := pointAt (𝒩.zeroAt T) x) (lift_fst _ _), comp_arrow,
    ← Category.assoc, pair_snd, hx, guardedStep, comp_arrow, Category.assoc,
    laterZero_map_assoc, ← Category.assoc, prepend_zero]

private theorem guardedTerm_succ (x : T ⟶ X) (n : T ⟶ 𝒩.N) :
    pointAt (n ≫ 𝒩.succ) x ≫ (guardedTerm 𝒩 hb F hF).arrow =
      atPrefix (consLeast hb (outputs (historyMap F hF)
        (prefixOf (pointAt n x ≫ (guardedTerm 𝒩 hb F hF).arrow)) x)) x := by
  have hx : pointAt n x ≫ (constant 𝒩 (𝟙 X)).base = x :=
    (lift_snd_assoc _ _ _).trans (Category.comp_id x)
  have hr : (constant 𝒩 (𝟙 X)).Res (pointAt (n ≫ 𝒩.succ) x) n (pointAt n x) := by
    refine (constant_res (𝟙 X) _ _ _).mpr
      ⟨?_, congrArg (lift n) (lift_snd _ _).symm⟩
    rw [pointAt, lift_fst]
    exact 𝒩.le_succ (𝒩.le_refl n)
  have hbase : (pointAt n x ≫ (guardedTerm 𝒩 hb F hF).arrow) ≫ (historyDiagram X 𝒩 M).base = x := by
    rw [base_comp, hx]
  have k := sharp_succ ρ (snd (constant 𝒩 (𝟙 X)) _ ≫ guardedStep (𝒩 := 𝒩) hb F hF)
    (z := pointAt (n ≫ 𝒩.succ) x) (lift_fst _ _) hr
  refine k.trans ?_
  rw [comp_arrow, ← Category.assoc, pair_snd, guardedStep, comp_arrow, ← Category.assoc,
    Category.assoc _ (laterSucc ρ _), laterSucc_map, ← Category.assoc, prepend_succ, base_comp]
  change atPrefix (consLeast hb (prefixOf ((pointAt n x ≫ (guardedTerm 𝒩 hb F hF).arrow) ≫ _)))
    ((pointAt n x ≫ (guardedTerm 𝒩 hb F hF).arrow) ≫ _) = _
  rw [hbase, outputs]
  have e := atPrefix_eta (pointAt n x ≫ (guardedTerm 𝒩 hb F hF).arrow)
  rw [hbase] at e
  rw [e]

/-- **`a₀ = ⊥`.** -/
theorem term_guardedHistory_zero (x : T ⟶ X) :
    term (x ≫ guardedHistory 𝒩 hb F hF) (𝒩.zeroAt T) = toUnit T ≫ b := by
  have k := guardedTerm_zero (𝒩 := 𝒩) hb F hF x
  rw [term, upTo_guardedHistory]
  refine (congrArg (fun t => lastOf (prefixOf t)) k).trans ?_
  rw [prefixOf_atPrefix, lastOf, single_len]
  exact single_head _

/-- **`a_{n+1} = F(a_n)`.** -/
theorem term_guardedHistory_succ (x : T ⟶ X) (n : T ⟶ 𝒩.N) :
    term (x ≫ guardedHistory 𝒩 hb F hF) (n ≫ 𝒩.succ) =
      lift (term (x ≫ guardedHistory 𝒩 hb F hF) n) x ≫ F := by
  have k := guardedTerm_succ (𝒩 := 𝒩) hb F hF x n
  rw [term, upTo_guardedHistory]
  refine (congrArg (fun t => lastOf (prefixOf t)) k).trans ?_
  rw [prefixOf_atPrefix, consLeast_last, ← lastOutput, lastOutput_historyMap, term,
    upTo_guardedHistory]

/-- The terms of the guarded history are determined by `a₀ = ⊥` and `a_{n+1} = F(a_n)`. -/
theorem terms_guardedHistory : terms (guardedHistory 𝒩 hb F hF) =
    𝒩.recP (toUnit X ≫ b) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ F) :=
  𝒩.recP_unique _ _ _
    (fun T x => by
      rw [terms_app, term_guardedHistory_zero, ← Category.assoc, toUnit_unique (x ≫ _)])
    fun T n x => by
      rw [terms_app, terms_app, term_guardedHistory_succ, comp_lift_assoc, lift_snd,
        lift_fst_assoc, lift_snd]

end Guarded

end InverseDiagram

end EffectiveDomainTheory
