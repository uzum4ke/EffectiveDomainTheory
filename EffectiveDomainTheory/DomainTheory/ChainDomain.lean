import EffectiveDomainTheory.DomainTheory.ApproximableMaps
import EffectiveDomainTheory.DomainTheory.ChainSuprema
import EffectiveDomainTheory.DomainTheory.GlobalEffectivePoints
import EffectiveDomainTheory.OrderTheory.AlgebraicCompletion
import EffectiveDomainTheory.PartialFunctions.SortedGraphs
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# The numerals with a point at infinity (§15, §16)

Let `ω = (N, ≤)` be the order of the numerals. Its ideal completion `Idl ω` is an effective dcpo
whose principal ideals `↓n` increase to a largest element `∞` (`NumeralObject.chainDomain`,
`NumeralObject.infinity`). Unless the topos is degenerate, `∞` lies below no `↓n`. This gives
two statements from the text.

* The section `y_D` of `sup : Idl D → D` need not be Scott-continuous (§16). For any `D` it is
  Scott-continuous exactly when every ideal of `D` is principal (`Ideal.yoneda_isScott_iff`), and
  this fails for `Idl ω` (`NumeralObject.degenerate_of_yoneda_scott`).
* An effective map need not send compact elements to compact elements (§15): the point
  `∞ : 1 → Idl ω` is effective, the element of `1` is compact and `∞` is not
  (`NumeralObject.infinityMap`, `NumeralObject.degenerate_of_infinity_compact`).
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

/-! ## When `y_D` is Scott-continuous -/

/-- The section `y_D : D → Idl D` of the supremum map is Scott-continuous exactly when every
ideal of `D` contains its supremum, that is when every ideal is principal. -/
theorem Ideal.yoneda_isScott_iff (D : Ideal.Algebra ρ) :
    (∃ g : D ⟶ Ideal.completionMonad.free.obj D.A, g.f = Ideal.yoneda D.A) ↔
      ∀ ⦃T : C⦄ (I : T ⟶ (Ideal.obj D.A).carrier), Ideal.Mem D.A (I ≫ D.a.arrow) I := by
  constructor
  · rintro ⟨g, hg⟩ T I
    have hI : I = (I ≫ D.a.arrow) ≫ (Ideal.yoneda D.A).arrow := by
      have h := g.h
      rw [hg] at h
      have hr := (Ideal.completionMonad (ρ := ρ)).right_unit D.A
      have k := congrArg OmegaFunctor.arrow (hr.symm.trans h)
      have k' := congrArg (I ≫ ·) k
      rw [Category.assoc]
      exact (Category.comp_id I).symm.trans k'
    have hm := (Ideal.mem_yoneda D.A (I ≫ D.a.arrow) (I ≫ D.a.arrow)).mpr (D.A.refl _)
    rwa [← hI] at hm
  · intro h
    refine ⟨⟨Ideal.yoneda D.A, ?_⟩, rfl⟩
    refine ((Ideal.completionMonad (ρ := ρ)).right_unit D.A).trans ?_
    apply OmegaFunctor.ext
    refine Ideal.ext D.A fun T I p => ?_
    change Ideal.Mem D.A p (I ≫ 𝟙 _) ↔ Ideal.Mem D.A p (I ≫ D.a.arrow ≫ (Ideal.yoneda D.A).arrow)
    rw [Category.comp_id, ← Category.assoc, Ideal.mem_yoneda]
    exact ⟨fun hp => Ideal.le_sup D hp, fun hp => Ideal.lower D.A hp (h I)⟩

/-! ## Principal ideals in an algebraic completion -/

namespace AbstractBasis

variable (B : OmegaCat ρ)

theorem algebraic_approx_iff (a b : T ⟶ B.carrier) :
    (algebraic ρ B).Approx a b ↔ B.relates a b := by
  have h := relation_holds (algebraic ρ B) a b
  rw [algebraic_relation] at h
  exact h.symm

/-- A generator belongs to every ideal above its principal ideal. -/
theorem algebraic_mem_of_basic_le {m : T ⟶ B.carrier}
    {I : T ⟶ (algebraic ρ B).rounded.carrier}
    (h : (algebraic ρ B).rounded.relates (m ≫ (algebraic ρ B).basic.arrow) I) :
    (algebraic ρ B).Mem m I := by
  have hm : (algebraic ρ B).Mem m (m ≫ (algebraic ρ B).basic.arrow) :=
    (mem_basic (algebraic ρ B) m m).mpr ((algebraic_approx_iff B m m).mpr (B.refl m))
  have k := ((algebraic ρ B).rounded_relates _ _).mp h (𝟙 T) m (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

/-- Principal ideals are ordered as their generators. -/
theorem algebraic_basic_relates (m n : T ⟶ B.carrier) :
    (algebraic ρ B).rounded.relates (m ≫ (algebraic ρ B).basic.arrow)
      (n ≫ (algebraic ρ B).basic.arrow) ↔ B.relates m n :=
  ⟨fun h => (algebraic_approx_iff B m n).mp
      ((mem_basic (algebraic ρ B) m n).mp (algebraic_mem_of_basic_le B h)),
    (algebraic ρ B).basic.map_rel⟩

end AbstractBasis

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## The ordered numerals -/

/-- `i ≤ k`, as `i < k + 1`. -/
def leMatrix : Subobject (𝒩.N ⊗ 𝒩.N) := pull (𝒩.N ◁ 𝒩.succ) 𝒩.lt

theorem holds_leMatrix (i k : T ⟶ 𝒩.N) :
    (leMatrix 𝒩).Factors (lift i k) ↔ 𝒩.lt.Factors (lift i (k ≫ 𝒩.succ)) := by
  rw [leMatrix, holds_pull, lift_whiskerLeft]

variable (ρ) in
/-- The numerals with their order. -/
abbrev chain : OmegaCat ρ :=
  OmegaCat.ofMatrix (leMatrix 𝒩)
    (fun _ x => (holds_leMatrix 𝒩 x x).mpr (𝒩.lt_succ_self x))
    (fun _ x y z hxy hyz => by
      rw [holds_leMatrix] at hxy hyz ⊢
      have k := lt_succ_cases ρ hxy (R := 𝒩.lt) (w := lift x (z ≫ 𝒩.succ))
        (fun S e he => by
          rw [comp_lift]
          exact lt_trans he (by simpa only [comp_lift] using holds_precomp hyz e))
        (fun S e he => by
          rw [comp_lift, he]
          simpa only [comp_lift] using holds_precomp hyz e)
      exact k)

variable (ρ) in
theorem chain_relates (i k : T ⟶ 𝒩.N) :
    (chain ρ 𝒩).relates i k ↔ 𝒩.lt.Factors (lift i (k ≫ 𝒩.succ)) := by
  unfold OmegaCat.relates
  rw [OmegaCat.matrix_ofMatrix]
  exact holds_leMatrix 𝒩 i k

variable (ρ) in
theorem chain_le_succ (n : T ⟶ 𝒩.N) : (chain ρ 𝒩).relates n (n ≫ 𝒩.succ) :=
  (chain_relates ρ 𝒩 _ _).mpr (lt_succ_of_lt 𝒩 (𝒩.lt_succ_self n))

theorem degenerate_of_succ_le {n : T ⟶ 𝒩.N} (h : (chain ρ 𝒩).relates (n ≫ 𝒩.succ) n) :
    Truth.Degenerate ρ T :=
  degenerate_of_lt_self ρ 𝒩 ((chain_relates ρ 𝒩 _ _).mp h)

/-! ## The effective dcpo `Idl ω` -/

/-- `ω` is an effective basis when `N` is overt. -/
theorem chain_isEffective (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : (AbstractBasis.algebraic ρ (chain ρ 𝒩)).IsEffective σ := by
  refine (AbstractBasis.algebraic_isEffective_iff _).mpr ⟨hN, ?_⟩
  rw [OmegaCat.matrix_ofMatrix]
  exact admissible_pullback ρ σ _ ((𝒩.isDecidable_lt ρ).admissible hD hbot)

/-- `Idl ω` with its Scott opens of `Σ`-valued trace. -/
abbrev chainDomain (hD : IsDominance ρ σ) : ObservedDcpo ρ σ :=
  (AbstractBasis.algebraic ρ (chain ρ 𝒩)).observed hD

variable (ρ) in
/-- The dcpo `Idl ω`. -/
abbrev chainDcpo : Ideal.Algebra ρ := (AbstractBasis.algebraic ρ (chain ρ 𝒩)).completion

variable (ρ) in
/-- `↓n`. -/
def chainPoint : chain ρ 𝒩 ⟶ (chainDcpo ρ 𝒩).A := (AbstractBasis.algebraic ρ (chain ρ 𝒩)).basic

theorem chainPoint_relates_iff (m n : T ⟶ 𝒩.N) :
    (chainDcpo ρ 𝒩).A.relates (m ≫ (chainPoint ρ 𝒩).arrow) (n ≫ (chainPoint ρ 𝒩).arrow) ↔
      (chain ρ 𝒩).relates m n :=
  AbstractBasis.algebraic_basic_relates (chain ρ 𝒩) m n

variable (ρ) in
/-- The sequence `n ↦ ↓n`. -/
abbrev chainPointSeq : 𝒩.N ⊗ 𝟙_ C ⟶ (chainDcpo ρ 𝒩).A.carrier := fst _ _ ≫ (chainPoint ρ 𝒩).arrow

theorem chainPointSeq_increasing :
    𝒩.IsIncreasing (chainDcpo ρ 𝒩).A (chainPointSeq ρ 𝒩) := fun T n γ => by
  rw [lift_fst_assoc, lift_fst_assoc]
  exact (chainPoint ρ 𝒩).map_rel (chain_le_succ ρ 𝒩 n)

variable (ρ) in
/-- `∞ = ⋁ₙ ↓n`. -/
def infinity : 𝟙_ C ⟶ (chainDcpo ρ 𝒩).A.carrier := dcpoSup (chainPointSeq_increasing 𝒩)

theorem chainPoint_le_infinity (n : T ⟶ 𝒩.N) :
    (chainDcpo ρ 𝒩).A.relates (n ≫ (chainPoint ρ 𝒩).arrow) (toUnit T ≫ infinity ρ 𝒩) := by
  have k := (dcpoSup_isChainSup (chainPointSeq_increasing (ρ := ρ) 𝒩)).le n (toUnit T)
  rwa [lift_fst_assoc] at k

/-- `∞` lies below no `↓n`. -/
theorem degenerate_of_infinity_le {n : T ⟶ 𝒩.N}
    (h : (chainDcpo ρ 𝒩).A.relates (toUnit T ≫ infinity ρ 𝒩) (n ≫ (chainPoint ρ 𝒩).arrow)) :
    Truth.Degenerate ρ T :=
  degenerate_of_succ_le 𝒩 ((chainPoint_relates_iff 𝒩 _ _).mp
    ((chainDcpo ρ 𝒩).A.trans (chainPoint_le_infinity 𝒩 (n ≫ 𝒩.succ)) h))

/-- The ideal generated by the principal ideals does not contain its supremum `∞`. -/
theorem degenerate_of_infinity_mem
    (h : Ideal.Mem (chainDcpo ρ 𝒩).A (toUnit T ≫ infinity ρ 𝒩)
      (toUnit T ≫ chainIdeal (chainPointSeq_increasing 𝒩))) : Truth.Degenerate ρ T := by
  rw [mem_chainIdeal] at h
  refine Truth.Degenerate.of_locally (h.map fun S e ⟨n, hn⟩ => ?_)
  rw [lift_fst_assoc, ← Category.assoc, comp_toUnit] at hn
  exact degenerate_of_infinity_le 𝒩 hn

/-- **§16: `y_D` need not be Scott-continuous.** For `D = Idl ω` it is Scott-continuous only when
the topos is degenerate. -/
theorem degenerate_of_yoneda_scott
    (h : ∃ g : chainDcpo ρ 𝒩 ⟶ Ideal.completionMonad.free.obj (chainDcpo ρ 𝒩).A,
      g.f = Ideal.yoneda (chainDcpo ρ 𝒩).A) : Truth.Degenerate ρ (𝟙_ C) := by
  have k := (Ideal.yoneda_isScott_iff _).mp h (chainIdeal (chainPointSeq_increasing 𝒩))
  refine degenerate_of_infinity_mem (T := 𝟙_ C) 𝒩 ?_
  rw [toUnit_unit, Category.id_comp, Category.id_comp]
  exact k

/-! ## Compact elements are not preserved -/

/-- `∞` is an effective point: every numeral belongs to it. -/
theorem infinity_mem_points (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : (ObservedDcpo.pts (chainDomain 𝒩 hD)).Factors (infinity ρ 𝒩) := by
  change (Points.points σ _ ((AbstractBasis.algebraic ρ (chain ρ 𝒩)).obs σ)).Factors _
  rw [AbstractBasis.points_eq hD (chain_isEffective 𝒩 hD hbot hN),
    AbstractBasis.factors_sigmaRounded_iff]
  have e : (AbstractBasis.algebraic ρ (chain ρ 𝒩)).memberFamily (infinity ρ 𝒩) = ⊤ := by
    refine eq_of_holds fun T w => iff_of_true ?_ (holds_top w)
    rw [← lift_comp_fst_snd w]
    refine (AbstractBasis.holds_memberFamily _ _ _ _).mpr ?_
    have k := AbstractBasis.algebraic_mem_of_basic_le (chain ρ 𝒩)
      (chainPoint_le_infinity 𝒩 (w ≫ fst _ _))
    rwa [toUnit_unique (toUnit T) (w ≫ snd _ _)] at k
  rw [e]
  exact Truth.isDecidable_top.admissible hD hbot

/-- The effective map `∞ : 1 → Idl ω`. -/
def infinityMap (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    ObservedDcpo.terminal ⟶ chainDomain 𝒩 hD :=
  (ObservedDcpo.globalPointsEquiv hD (chainDomain 𝒩 hD)).symm
    ((ObservedDcpo.pts (chainDomain 𝒩 hD)).factorThru _ (infinity_mem_points 𝒩 hD hbot hN))

theorem infinityMap_value (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) :
    (toUnit (𝟙_ C) : 𝟙_ C ⟶ (ObservedDcpo.terminal (ρ := ρ) (σ := σ)).dcpo.A.carrier) ≫
      (infinityMap 𝒩 hD hbot hN).map.f.arrow = infinity ρ 𝒩 := by
  have k := ObservedDcpo.globalPointsEquiv_arrow hD _ (infinityMap 𝒩 hD hbot hN)
  rw [infinityMap, Equiv.apply_symm_apply] at k
  rw [infinityMap, ← k]
  exact Subobject.factorThru_arrow _ _ _

/-- The element of the terminal effective dcpo is compact. -/
theorem terminal_compact (x : T ⟶ (ObservedDcpo.terminal (ρ := ρ) (σ := σ)).dcpo.A.carrier) :
    (Ideal.compactLocus (ObservedDcpo.terminal (ρ := ρ) (σ := σ)).dcpo).Factors x := by
  rw [Ideal.compact_iff, Ideal.wayBelow_iff]
  intro S e I _
  obtain ⟨V, d, hd, a, ha⟩ := Ideal.inhabited _ I
  have := hd
  have hx : a = d ≫ e ≫ x := Subsingleton.elim (α := V ⟶ 𝟙_ C) _ _
  rw [hx] at ha
  exact Ideal.mem_reflect _ d ha

/-- **§15: effective maps need not send compact elements to compact elements.** The value `∞` of
`infinityMap` at the compact element of `1` is compact only when the topos is degenerate. -/
theorem degenerate_of_infinity_compact
    (h : (Ideal.compactLocus (chainDcpo ρ 𝒩)).Factors (infinity ρ 𝒩)) :
    Truth.Degenerate ρ (𝟙_ C) := by
  rw [Ideal.compact_iff, Ideal.wayBelow_iff] at h
  refine degenerate_of_infinity_mem (T := 𝟙_ C) 𝒩 ?_
  have k := h (𝟙 _) (chainIdeal (chainPointSeq_increasing 𝒩)) (by
    rw [Category.id_comp]
    exact (chainDcpo ρ 𝒩).A.refl _)
  rw [toUnit_unit]
  rw [Category.id_comp] at k ⊢
  rw [Category.id_comp]
  exact k

end NumeralObject

end EffectiveDomainTheory
