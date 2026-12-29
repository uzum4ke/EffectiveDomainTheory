import EffectiveDomainTheory.DomainTheory.ChainDomain
import EffectiveDomainTheory.DomainTheory.CoverExtension
import EffectiveDomainTheory.DomainTheory.GeneratingCovers

/-!
# A cover completion with new directed limits (§16)

A directed-cover completion need not be a quotient of the ideal completion of its generators.
Let `P = N × N` with `(m, n) ≤ (m', n')` when `m = m'` and `n ≤ n'`, and cover `(m, n)` by the
next row `{(m + 1, k) | k}`. In the completion the suprema `c_m` of the rows form a new
increasing sequence (`RowCovers.rowSup_le_succ`). Its supremum `w` (`RowCovers.limit`) is a
directed limit which is not the value of any ideal of `P`
(`RowCovers.degenerate_of_value_limit`), so the canonical map `Idl P → D_C(P)` is not a regular
epimorphism (`RowCovers.degenerate_of_isRegularEpi`).

The proof uses the row number `(m, n) ↦ ↓m` with values in `Idl ω`. It respects the covers, so it
extends to a Scott-continuous map on the completion. An ideal of `P` lies in one row, so its
value has row number `↓m` for some `m`, whereas the row number of `w` lies above every `↓m`.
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
variable {Γ S T : C}

/-! ## A cover completion with new directed limits -/

namespace RowCovers

open NumeralObject

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- `P = N × N` with `(m, n) ≤ (m', n')` when `m = m'` and `n ≤ n'`. -/
abbrev rows : OmegaCat ρ := (OmegaCat.discrete ρ 𝒩.N).product (chain ρ 𝒩)

theorem rows_relates (p q : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    (rows ρ 𝒩).relates p q ↔ p ≫ fst _ _ = q ≫ fst _ _ ∧
      (chain ρ 𝒩).relates (p ≫ snd _ _) (q ≫ snd _ _) := by
  rw [OmegaCat.product_relates, OmegaCat.discrete_relates]

/-- The row `k ↦ (m, k)`, with the parameter `m`. -/
abbrev row : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N ⊗ 𝒩.N := lift (snd _ _) (fst _ _)

/-- The next row `k ↦ (m + 1, k)`, with the parameter `(m, n)`. -/
abbrev nextRow : 𝒩.N ⊗ (𝒩.N ⊗ 𝒩.N) ⟶ 𝒩.N ⊗ 𝒩.N :=
  lift (snd _ _ ≫ fst _ _ ≫ 𝒩.succ) (fst _ _)

omit [Regular C] [MonoidalClosed C] in
theorem lift_row (m k : T ⟶ 𝒩.N) : lift k m ≫ row 𝒩 = lift m k := by
  rw [comp_lift, lift_fst, lift_snd]

omit [Regular C] [MonoidalClosed C] in
theorem lift_nextRow (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (k : T ⟶ 𝒩.N) :
    lift k p ≫ nextRow 𝒩 = lift (p ≫ fst _ _ ≫ 𝒩.succ) k := by
  rw [comp_lift, lift_fst, lift_snd_assoc]

theorem rows_le_succ (m k : T ⟶ 𝒩.N) :
    (rows ρ 𝒩).relates (lift m k) (lift m (k ≫ 𝒩.succ)) :=
  (rows_relates 𝒩 _ _).mpr ⟨by rw [lift_fst, lift_fst], by
    rw [lift_snd, lift_snd]
    exact chain_le_succ ρ 𝒩 k⟩

theorem row_increasing : 𝒩.IsIncreasing (rows ρ 𝒩) (row 𝒩) := fun T n γ => by
  rw [lift_row, lift_row]
  exact rows_le_succ 𝒩 γ n

theorem nextRow_increasing : 𝒩.IsIncreasing (rows ρ 𝒩) (nextRow 𝒩) := fun T n γ => by
  rw [lift_nextRow, lift_nextRow]
  exact rows_le_succ 𝒩 _ n

variable (ρ) in
/-- The covers `(m, n) ◁ {(m + 1, k) | k}`. -/
abbrev presentation : CoverPresentation ρ where
  base := rows ρ 𝒩
  index := 𝒩.N ⊗ 𝒩.N
  endpoint := 𝟙 _
  cover := chainIdeal (nextRow_increasing 𝒩)

variable (ρ) in
/-- The canonical map `Idl P → D_C(P)`, which takes suprema of the images of the generators. -/
def canonical : (Ideal.completionMonad.free.obj (rows ρ 𝒩)).A ⟶ (presentation ρ 𝒩).dcpo.A :=
  Ideal.completionFunctor.map (presentation ρ 𝒩).unitHom ≫ (presentation ρ 𝒩).dcpo.a

/-- `k ↦ η(m, k)`. -/
abbrev rowSeq : 𝒩.N ⊗ 𝒩.N ⟶ (presentation ρ 𝒩).dcpo.A.carrier :=
  row 𝒩 ≫ (presentation ρ 𝒩).unitHom.arrow

theorem rowSeq_increasing : 𝒩.IsIncreasing (presentation ρ 𝒩).dcpo.A (rowSeq (ρ := ρ) 𝒩) :=
  (row_increasing 𝒩).map (presentation ρ 𝒩).unitHom

variable (ρ) in
/-- The supremum `c_m = ⋁ₖ η(m, k)` of the `m`-th row. -/
def rowSup : 𝒩.N ⟶ (presentation ρ 𝒩).dcpo.A.carrier := dcpoSup (rowSeq_increasing 𝒩)

theorem unit_le_rowSup (m k : T ⟶ 𝒩.N) : (presentation ρ 𝒩).dcpo.A.relates
    (lift m k ≫ (presentation ρ 𝒩).unitHom.arrow) (m ≫ rowSup ρ 𝒩) := by
  have h := (dcpoSup_isChainSup (rowSeq_increasing (ρ := ρ) 𝒩)).le k m
  rwa [← Category.assoc, lift_row] at h

/-- The value of the cover of `(m, n)` lies below `c_{m + 1}`. -/
theorem cover_le_rowSup (p : T ⟶ 𝒩.N ⊗ 𝒩.N) : (presentation ρ 𝒩).dcpo.A.relates
    ((p ≫ chainIdeal (nextRow_increasing (ρ := ρ) 𝒩)) ≫
      (Ideal.completionFunctor.map (presentation ρ 𝒩).unitHom ≫
        (presentation ρ 𝒩).dcpo.a).arrow) ((p ≫ fst _ _ ≫ 𝒩.succ) ≫ rowSup ρ 𝒩) := by
  refine (CoverPresentation.map_sup_le_iff (E := (presentation ρ 𝒩).dcpo)
    (presentation ρ 𝒩).unitHom _ _).mpr fun S d r hr => ?_
  rw [← Category.assoc, mem_chainIdeal] at hr
  obtain ⟨V, c, hc, j, hj⟩ := hr
  rw [lift_nextRow] at hj
  have h₁ := (presentation ρ 𝒩).unitHom.map_rel hj
  have h₂ := unit_le_rowSup (ρ := ρ) 𝒩 ((c ≫ d ≫ p) ≫ fst _ _ ≫ 𝒩.succ) j
  refine (presentation ρ 𝒩).dcpo.A.reflect c ?_
  have h₃ := (presentation ρ 𝒩).dcpo.A.trans h₁ h₂
  simpa only [Category.assoc] using h₃

/-- The covers give `c_m ≤ c_{m + 1}`. -/
theorem rowSup_le_succ (m : T ⟶ 𝒩.N) : (presentation ρ 𝒩).dcpo.A.relates
    (m ≫ rowSup ρ 𝒩) ((m ≫ 𝒩.succ) ≫ rowSup ρ 𝒩) := by
  refine (dcpoSup_isChainSup (rowSeq_increasing (ρ := ρ) 𝒩) m _).mpr fun S e k => ?_
  rw [← Category.assoc, lift_row]
  have h := (presentation ρ 𝒩).respects_unitHom (lift (e ≫ m) k)
  have h' := cover_le_rowSup (ρ := ρ) 𝒩 (lift (e ≫ m) k)
  rw [lift_fst_assoc] at h'
  have h₁ : (presentation ρ 𝒩).dcpo.A.relates
      (lift (e ≫ m) k ≫ (presentation ρ 𝒩).unitHom.arrow)
      ((lift (e ≫ m) k ≫ chainIdeal (nextRow_increasing (ρ := ρ) 𝒩)) ≫
        (Ideal.completionFunctor.map (presentation ρ 𝒩).unitHom ≫
          (presentation ρ 𝒩).dcpo.a).arrow) := by
    have e₁ : lift (e ≫ m) k ≫ (presentation ρ 𝒩).endpoint ≫
        (presentation ρ 𝒩).unitHom.arrow =
          lift (e ≫ m) k ≫ (presentation ρ 𝒩).unitHom.arrow :=
      congrArg (lift (e ≫ m) k ≫ ·) (Category.id_comp _)
    rw [e₁] at h
    rw [Category.assoc]
    exact h
  have h₂ := (presentation ρ 𝒩).dcpo.A.trans h₁ h'
  rw [← Category.assoc e, ← Category.assoc e]
  exact h₂

/-- `m ↦ c_m`. -/
abbrev supSeq : 𝒩.N ⊗ 𝟙_ C ⟶ (presentation ρ 𝒩).dcpo.A.carrier := fst _ _ ≫ rowSup ρ 𝒩

theorem supSeq_increasing : 𝒩.IsIncreasing (presentation ρ 𝒩).dcpo.A (supSeq (ρ := ρ) 𝒩) :=
  fun T n γ => by
    rw [lift_fst_assoc, lift_fst_assoc]
    exact rowSup_le_succ 𝒩 n

variable (ρ) in
/-- The additional directed limit `w = ⋁ₘ c_m`. -/
def limit : 𝟙_ C ⟶ (presentation ρ 𝒩).dcpo.A.carrier := dcpoSup (supSeq_increasing 𝒩)

theorem unit_le_limit (p : T ⟶ 𝒩.N ⊗ 𝒩.N) : (presentation ρ 𝒩).dcpo.A.relates
    (p ≫ (presentation ρ 𝒩).unitHom.arrow) (toUnit T ≫ limit ρ 𝒩) := by
  have h₁ := unit_le_rowSup (ρ := ρ) 𝒩 (p ≫ fst _ _) (p ≫ snd _ _)
  have h₂ := (dcpoSup_isChainSup (supSeq_increasing (ρ := ρ) 𝒩)).le (p ≫ fst _ _) (toUnit T)
  rw [lift_fst_assoc] at h₂
  rw [lift_comp_fst_snd] at h₁
  exact (presentation ρ 𝒩).dcpo.A.trans h₁ h₂

/-! ### The row number as a test map -/

variable (ρ) in
/-- `(m, n) ↦ ↓m`, a monotone map to `Idl ω`. -/
def rowNumber : rows ρ 𝒩 ⟶ (chainDcpo ρ 𝒩).A :=
  OmegaCat.first (OmegaCat.discrete ρ 𝒩.N) (chain ρ 𝒩) ≫
    OmegaFunctor.ofArrow (P := OmegaCat.discrete ρ 𝒩.N) (chainPoint ρ 𝒩).arrow (by
      intro T p q h
      rw [(OmegaCat.discrete_relates ..).mp h]
      exact (chainDcpo ρ 𝒩).A.refl _)

theorem rowNumber_arrow : (rowNumber ρ 𝒩).arrow = fst _ _ ≫ (chainPoint ρ 𝒩).arrow := rfl

theorem rowNumber_respects :
    (presentation ρ 𝒩).Respects (D := chainDcpo ρ 𝒩) (rowNumber ρ 𝒩) := by
  intro T c
  have hm : Ideal.Mem (rows ρ 𝒩) (lift (𝒩.zeroAt T) c ≫ nextRow 𝒩)
      (𝟙 T ≫ c ≫ chainIdeal (nextRow_increasing (ρ := ρ) 𝒩)) := by
    rw [Category.id_comp]
    exact term_mem_chainIdeal _ _ _
  have h₁ := (CoverPresentation.map_sup_le_iff (E := chainDcpo ρ 𝒩) (rowNumber ρ 𝒩)
    (c ≫ chainIdeal (nextRow_increasing (ρ := ρ) 𝒩)) _).mp ((chainDcpo ρ 𝒩).A.refl _) (𝟙 T) _ hm
  have h₂ := (chainPoint ρ 𝒩).map_rel (chain_le_succ ρ 𝒩 (c ≫ fst _ _))
  have e₁ : (lift (𝒩.zeroAt T) c ≫ nextRow 𝒩) ≫ (rowNumber ρ 𝒩).arrow =
      ((c ≫ fst _ _) ≫ 𝒩.succ) ≫ (chainPoint ρ 𝒩).arrow := by
    rw [lift_nextRow, rowNumber_arrow, lift_fst_assoc]
    simp only [Category.assoc]
  have e₂ : c ≫ (presentation ρ 𝒩).endpoint ≫ (rowNumber ρ 𝒩).arrow =
      (c ≫ fst _ _) ≫ (chainPoint ρ 𝒩).arrow := by
    rw [Category.assoc]
    exact congrArg (c ≫ ·) (Category.id_comp _)
  rw [e₁, Category.id_comp, Category.assoc c (chainIdeal _)] at h₁
  rw [e₂]
  exact (chainDcpo ρ 𝒩).A.trans h₂ h₁

variable (ρ) in
/-- The Scott-continuous extension of the row number to the completion. -/
def rowNumberMap : (presentation ρ 𝒩).dcpo ⟶ chainDcpo ρ 𝒩 :=
  (presentation ρ 𝒩).extension (rowNumber ρ 𝒩) (rowNumber_respects 𝒩)

theorem unit_rowNumberMap (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    (p ≫ (presentation ρ 𝒩).unitHom.arrow) ≫ (rowNumberMap ρ 𝒩).f.arrow =
      (p ≫ fst _ _) ≫ (chainPoint ρ 𝒩).arrow := by
  have h := congrArg OmegaFunctor.arrow
    ((presentation ρ 𝒩).unit_extension (rowNumber ρ 𝒩) (rowNumber_respects 𝒩))
  rw [OmegaFunctor.arrow_comp] at h
  rw [Category.assoc, Category.assoc]
  exact congrArg (p ≫ ·) h

/-- The extension takes the value of an ideal to the supremum of the row numbers. -/
theorem canonical_rowNumberMap : canonical ρ 𝒩 ≫ (rowNumberMap ρ 𝒩).f =
    Ideal.completionFunctor.map (rowNumber ρ 𝒩) ≫ (chainDcpo ρ 𝒩).a := by
  have h := (presentation ρ 𝒩).unit_extension (rowNumber ρ 𝒩) (rowNumber_respects 𝒩)
  have k := (rowNumberMap ρ 𝒩).h
  rw [canonical, Category.assoc]
  refine (congrArg (Ideal.completionFunctor.map (presentation ρ 𝒩).unitHom ≫ ·) k.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (chainDcpo ρ 𝒩).a) (Ideal.completionFunctor.map_comp
    (presentation ρ 𝒩).unitHom (rowNumberMap ρ 𝒩).f).symm).trans ?_
  exact congrArg (fun f => Ideal.completionFunctor.map f ≫ (chainDcpo ρ 𝒩).a) h

/-- On an ideal containing `(m, k)`, the value of the row number is `↓m`. -/
theorem canonical_rowNumber_le {I : T ⟶ (Ideal.obj (rows ρ 𝒩)).carrier} {p : T ⟶ 𝒩.N ⊗ 𝒩.N}
    (hp : Ideal.Mem (rows ρ 𝒩) p I) : (chainDcpo ρ 𝒩).A.relates
      ((I ≫ (canonical ρ 𝒩).arrow) ≫ (rowNumberMap ρ 𝒩).f.arrow)
      ((p ≫ fst _ _) ≫ (chainPoint ρ 𝒩).arrow) := by
  have e : (I ≫ (canonical ρ 𝒩).arrow) ≫ (rowNumberMap ρ 𝒩).f.arrow =
      I ≫ (Ideal.completionFunctor.map (rowNumber ρ 𝒩) ≫ (chainDcpo ρ 𝒩).a).arrow :=
    (Category.assoc _ _ _).trans
      (congrArg (fun f => I ≫ OmegaFunctor.arrow f) (canonical_rowNumberMap 𝒩))
  rw [e]
  refine (CoverPresentation.map_sup_le_iff (E := chainDcpo ρ 𝒩) (rowNumber ρ 𝒩) I _).mpr
    fun S d q hq => ?_
  obtain ⟨V, c, hc, z, -, hz₁, hz₂⟩ := Ideal.directed _ hq (Ideal.mem_reindex _ hp d)
  have h₁ := ((rows_relates 𝒩 _ _).mp hz₁).1.trans ((rows_relates 𝒩 _ _).mp hz₂).1.symm
  have hq' : q ≫ fst _ _ = d ≫ p ≫ fst _ _ :=
    (cancel_epi c).mp (by simpa only [Category.assoc] using h₁)
  have e' : q ≫ (rowNumber ρ 𝒩).arrow = d ≫ (p ≫ fst _ _) ≫ (chainPoint ρ 𝒩).arrow := by
    rw [rowNumber_arrow, ← Category.assoc, hq', Category.assoc]
  rw [e']
  exact (chainDcpo ρ 𝒩).A.refl _

/-- **§16: the completion has directed limits that come from no ideal of generators.** The limit
`w` is the value of an ideal of `P` only in a degenerate context. -/
theorem degenerate_of_value_limit {I : T ⟶ (Ideal.obj (rows ρ 𝒩)).carrier}
    (h : I ≫ (canonical ρ 𝒩).arrow = toUnit T ≫ limit ρ 𝒩) : Truth.Degenerate ρ T := by
  refine Truth.Degenerate.of_locally ((Ideal.inhabited _ I).map fun S e ⟨p, hp⟩ => ?_)
  have h₁ := canonical_rowNumber_le 𝒩 hp
  have hw : (e ≫ I) ≫ (canonical ρ 𝒩).arrow = toUnit S ≫ limit ρ 𝒩 := by
    rw [Category.assoc, h, ← Category.assoc, comp_toUnit]
  rw [hw] at h₁
  have h₂ := (rowNumberMap ρ 𝒩).f.map_rel
    (unit_le_limit (ρ := ρ) 𝒩 (lift (p ≫ fst _ _ ≫ 𝒩.succ) (𝒩.zeroAt S)))
  rw [unit_rowNumberMap, lift_fst, ← Category.assoc p] at h₂
  exact degenerate_of_succ_le 𝒩 ((chainPoint_relates_iff 𝒩 _ _).mp
    ((chainDcpo ρ 𝒩).A.trans h₂ h₁))

/-- The canonical map from the ideal completion of the generators to the cover completion is a
regular epimorphism only when the topos is degenerate. -/
theorem degenerate_of_isRegularEpi (h : IsRegularEpi (canonical ρ 𝒩).arrow) :
    Truth.Degenerate ρ (𝟙_ C) := by
  have hq : IsRegularEpi (pullback.snd (canonical ρ 𝒩).arrow (limit ρ 𝒩)) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (canonical ρ 𝒩).arrow (limit ρ 𝒩)) h
  refine Truth.Degenerate.of_cover (pullback.snd (canonical ρ 𝒩).arrow (limit ρ 𝒩))
    (degenerate_of_value_limit (I := pullback.fst (canonical ρ 𝒩).arrow (limit ρ 𝒩)) 𝒩 ?_)
  rw [pullback.condition, toUnit_unique (pullback.snd _ _) (toUnit _)]

end RowCovers

end EffectiveDomainTheory
