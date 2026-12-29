import EffectiveDomainTheory.PartialFunctions.Guarded.Histories
import EffectiveDomainTheory.PartialFunctions.Guarded.IdealImages
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedSuprema

/-!
# The algebra structures on the stages of `Hist X` (after Definition 36.7)

Let `K` be an algebra of the submonad `J = J_Σ`. An admitted ideal `I` of a stage of `Hist K` has a
supremum, which is computed entrywise: `(⋁ I)_i = ⋁ {a_i | a ∈ I}`
(`InverseDiagram.entry_historyJoin_le`). Truncation preserves these suprema. So the stages of
`Hist K` are algebras and the restrictions are morphisms of algebras
(`InverseDiagram.historyAlgebra`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable (X 𝒩) (K : (Admitted.submonad ρ σ).Algebra)

/-- The ideals of the stages of `Hist K`. -/
abbrev historyIdeals : C := (idealFamily σ (histories X 𝒩 K.A)).left

/-- The entry `a_i`, as a function of the prefix `a` and a parameter which contains `i`. -/
private def entryArrow :
    (histories X 𝒩 K.A).carrier.total ⊗ (𝒩.N ⊗ historyIdeals X 𝒩 K) ⟶ K.A.carrier :=
  entry (prefixOf (X := X) (fst (historyDiagram X 𝒩 K.A).total _)) (snd _ _ ≫ fst _ _)

variable {X 𝒩 K} in
private theorem entryArrow_app (a : T ⟶ (historyDiagram X 𝒩 K.A).total)
    (t : T ⟶ 𝒩.N ⊗ historyIdeals X 𝒩 K) :
    lift a t ≫ entryArrow X 𝒩 K = entry (prefixOf a) (t ≫ fst _ _) := by
  refine (comp_entry _ _ _).trans ?_
  rw [comp_prefixOf]
  exact congrArg₂ (fun b i => entry (prefixOf (X := X) b) i) (lift_fst a t)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (lift_snd a t)))

private theorem monotone_entryArrow : MonotoneOn (P := histories X 𝒩 K.A) (entryArrow X 𝒩 K) := by
  intro S t a b h
  refine (congrArg₂ K.A.relates (entryArrow_app a t) (entryArrow_app b t)).mpr ?_
  have k := ((below_histories a b).mp h).2.2 (𝟙 S) (t ≫ fst _ _)
  rwa [Category.id_comp, Category.id_comp] at k

/-- The suprema of the entries. -/
private theorem exists_entrySup : ∃ v : 𝒩.N ⊗ historyIdeals X 𝒩 K ⟶ K.A.carrier,
    ∀ ⦃S : C⦄ (I : S ⟶ historyIdeals X 𝒩 K) (i : S ⟶ 𝒩.N) (z : S ⟶ K.A.carrier),
      K.A.relates (lift i I ≫ v) z ↔ ∀ ⦃U : C⦄ (e : U ⟶ S)
        (a : U ⟶ (historyDiagram X 𝒩 K.A).total),
          InIdeal (σ := σ) (P := histories X 𝒩 K.A) a (e ≫ I) →
            K.A.relates (entry (prefixOf a) (e ≫ i)) (e ≫ z) := by
  obtain ⟨J, hJ⟩ := exists_image (σ := σ) (P := histories X 𝒩 K.A) (snd 𝒩.N _)
    (monotone_entryArrow X 𝒩 K)
  refine ⟨J ≫ K.a.arrow, fun S I i z => ?_⟩
  rw [← Category.assoc, (Admitted.submonad ρ σ).algebra_sup_le K]
  constructor
  · intro h U e a ha
    refine h e _ ?_
    rw [← Category.assoc]
    refine (hJ (e ≫ lift i I) _).mpr (Locally.here ⟨a, ?_, ?_⟩)
    · rw [Category.id_comp, Category.assoc, lift_snd]
      exact ha
    · rw [Category.id_comp, Category.id_comp]
      refine (congrArg (K.A.relates _) (entryArrow_app a _)).mpr ?_
      rw [Category.assoc, lift_fst]
      exact K.A.refl _
  · intro h U e p hp
    rw [← Category.assoc] at hp
    obtain ⟨V, d, hd, a, ha, hpa⟩ := (hJ (e ≫ lift i I) p).mp hp
    refine K.A.reflect d (K.A.trans hpa ?_)
    refine (congrArg (K.A.relates · _) (entryArrow_app a _)).mpr ?_
    have k := h (d ≫ e) a (by
      have k' := ha
      rwa [Category.assoc, lift_snd, ← Category.assoc] at k')
    rwa [Category.assoc, Category.assoc, lift_fst, ← Category.assoc, ← Category.assoc d e z]

theorem exists_historyJoin : ∃ w : historyIdeals X 𝒩 K ⟶ 𝒩.Prefix K.A,
    w ≫ 𝒩.len K.A = idealStage σ (histories X 𝒩 K.A) ∧
      ∀ ⦃S : C⦄ (I : S ⟶ historyIdeals X 𝒩 K) (i : S ⟶ 𝒩.N) (z : S ⟶ K.A.carrier),
        𝒩.le.Factors (lift i (I ≫ idealStage σ (histories X 𝒩 K.A))) →
          (K.A.relates (entry (I ≫ w) i) z ↔ ∀ ⦃U : C⦄ (e : U ⟶ S)
            (a : U ⟶ (historyDiagram X 𝒩 K.A).total),
              InIdeal (σ := σ) (P := histories X 𝒩 K.A) a (e ≫ I) →
                K.A.relates (entry (prefixOf a) (e ≫ i)) (e ≫ z)) := by
  obtain ⟨v, hv⟩ := exists_entrySup X 𝒩 K
  obtain ⟨w, hl, he⟩ := exists_prefix (idealStage σ (histories X 𝒩 K.A)) v
    fun S I i j hij hj => (hv I i _).mpr fun U e a ha => by
      have k := (hv I j _).mp (K.A.refl _) e a ha
      exact K.A.trans (entry_mono _ (𝒩.le_precomp hij e)) k
  exact ⟨w, hl, fun S I i z hi => by rw [he I i hi]; exact hv I i z⟩

/-- **The supremum of an admitted ideal of prefixes.** -/
def historyJoin : historyIdeals X 𝒩 K ⟶ 𝒩.Prefix K.A := (exists_historyJoin X 𝒩 K).choose

variable {X 𝒩 K}

theorem historyJoin_len : historyJoin X 𝒩 K ≫ 𝒩.len K.A = idealStage σ (histories X 𝒩 K.A) :=
  (exists_historyJoin X 𝒩 K).choose_spec.1

/-- **Suprema are componentwise**: `(⋁ I)_i` is the least upper bound of the entries `a_i` for
`a ∈ I`. -/
theorem entry_historyJoin_le (I : T ⟶ historyIdeals X 𝒩 K) (i : T ⟶ 𝒩.N) (z : T ⟶ K.A.carrier) :
    K.A.relates (entry (I ≫ historyJoin X 𝒩 K) i) z ↔ ∀ ⦃S : C⦄ (e : S ⟶ T)
      (a : S ⟶ (historyDiagram X 𝒩 K.A).total),
        InIdeal (σ := σ) (P := histories X 𝒩 K.A) a (e ≫ I) →
          K.A.relates (entry (prefixOf a) (e ≫ i)) (e ≫ z) := by
  have hl : (I ≫ historyJoin X 𝒩 K) ≫ 𝒩.len K.A = I ≫ idealStage σ (histories X 𝒩 K.A) := by
    rw [Category.assoc, historyJoin_len]
  rw [← entry_min (I ≫ historyJoin X 𝒩 K) i, hl]
  refine ((exists_historyJoin X 𝒩 K).choose_spec.2 I _ z (𝒩.min_le_right ρ _ _)).trans
    (forall₄_congr fun S e a ha => ?_)
  have hs : prefixOf a ≫ 𝒩.len K.A = e ≫ I ≫ idealStage σ (histories X 𝒩 K.A) :=
    (prefixOf_len a).trans (ha.stage.trans (Category.assoc _ _ _))
  rw [← entry_min (prefixOf a) (e ≫ i), hs, ← Category.assoc e, comp_lift]

/-- **The supremum of an ideal of a stage**, over the base point of the ideal. -/
def historySupremum : historyIdeals X 𝒩 K ⟶ (historyDiagram X 𝒩 K.A).total :=
  atPrefix (historyJoin X 𝒩 K) (idealBase σ (histories X 𝒩 K.A))

theorem comp_historySupremum (I : T ⟶ historyIdeals X 𝒩 K) : I ≫ historySupremum =
    atPrefix (I ≫ historyJoin X 𝒩 K) (I ≫ idealBase σ (histories X 𝒩 K.A)) :=
  comp_atPrefix _ _ _

/-- Truncation preserves the suprema. -/
theorem takes_historyJoin {I I' : T ⟶ historyIdeals X 𝒩 K} {m : T ⟶ 𝒩.N}
    (h : IdealRes (σ := σ) (P := histories X 𝒩 K.A) I m I') :
    Takes (I ≫ historyJoin X 𝒩 K) m (I' ≫ historyJoin X 𝒩 K) := by
  have hl : ∀ I : T ⟶ historyIdeals X 𝒩 K, (I ≫ historyJoin X 𝒩 K) ≫ 𝒩.len K.A =
      I ≫ idealStage σ (histories X 𝒩 K.A) := fun I => by rw [Category.assoc, historyJoin_len]
  refine ⟨by rw [hl]; exact h.le, (hl I').trans h.stage, fun S e i hi => ?_⟩
  have key : ∀ z : S ⟶ K.A.carrier, K.A.relates (entry (e ≫ I' ≫ historyJoin X 𝒩 K) i) z ↔
      K.A.relates (entry (e ≫ I ≫ historyJoin X 𝒩 K) i) z := by
    intro z
    rw [← Category.assoc, ← Category.assoc, entry_historyJoin_le, entry_historyJoin_le]
    constructor
    · intro k U d a ha
      rw [← Category.assoc] at ha
      obtain ⟨a', hr⟩ := exists_res (A := historyDiagram X 𝒩 K.A) (a := a) (m := (d ≫ e) ≫ m) (by
        have k' := 𝒩.le_precomp h.le (d ≫ e)
        rw [← Category.assoc] at k'
        exact (congrArg (fun t => 𝒩.le.Factors (lift ((d ≫ e) ≫ m) t)) ha.stage).mpr k')
      have ht := ((history_res _ _ _).mp hr).1
      have k' := k d a' (by
        rw [← Category.assoc]
        exact h.sub (d ≫ e) a a' ha hr)
      have he := ht.entry (𝟙 U) (d ≫ i) (by
        rw [Category.id_comp, Category.assoc]
        exact 𝒩.le_precomp hi d)
      rw [Category.id_comp, Category.id_comp] at he
      rwa [he] at k'
    · intro k U d b hb
      rw [← Category.assoc] at hb
      obtain ⟨V, c, hc, a, a', ha, hr, hba⟩ := h.dense (d ≫ e) b hb
      refine K.A.reflect c ?_
      have ht := ((history_res _ _ _).mp hr).1
      have k' := k (c ≫ d) a (by simpa only [Category.assoc] using ha)
      have he := ht.entry (𝟙 V) (c ≫ d ≫ i) (by
        have k := 𝒩.le_precomp hi (c ≫ d)
        simpa only [Category.id_comp, Category.assoc] using k)
      rw [Category.id_comp, Category.id_comp] at he
      have k₂ := ((below_histories _ _).mp hba).2.2 (𝟙 V) (c ≫ d ≫ i)
      rw [Category.id_comp, Category.id_comp, he, ← comp_prefixOf] at k₂
      rw [comp_entry]
      refine K.A.trans k₂ ?_
      simpa only [Category.assoc] using k'
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

variable (X 𝒩 K) in
theorem isStagedSup_history :
    IsStagedSup σ (histories X 𝒩 K.A) (historySupremum (X := X) (𝒩 := 𝒩) (K := K)) where
  over := by
    refine (comp_lift _ _ _).trans ?_
    refine (congrArg₂ lift ((atPrefix_stage _ _).trans historyJoin_len)
      (atPrefix_base _ _)).trans ?_
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  sup_le T I b hs hb := by
    rw [comp_historySupremum]
    refine (below_histories _ _).trans ?_
    rw [atPrefix_stage, atPrefix_base, prefixOf_atPrefix, Category.assoc, historyJoin_len]
    constructor
    · rintro ⟨-, -, h⟩ S e a ha
      refine (below_histories _ _).mpr ⟨?_, ?_, fun U d i => ?_⟩
      · refine ha.stage.trans ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (e ≫ ·) hs.symm
      · refine ha.base.trans ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (e ≫ ·) hb.symm
      · have k := h (d ≫ e) i
        rw [← Category.assoc, entry_historyJoin_le] at k
        have k' := k (𝟙 U) (d ≫ a) (by
          rw [Category.id_comp, Category.assoc]
          exact ha.comp d)
        rw [Category.id_comp, Category.id_comp, ← comp_prefixOf, Category.assoc,
          comp_prefixOf b] at k'
        exact k'
    · intro h
      refine ⟨hs.symm, hb.symm, fun S e i => ?_⟩
      rw [← Category.assoc, entry_historyJoin_le]
      intro U d a ha
      have k := ((below_histories _ _).mp (h (d ≫ e) a (by rwa [Category.assoc]))).2.2 (𝟙 U)
        (d ≫ i)
      rw [Category.id_comp, Category.id_comp, ← comp_prefixOf, Category.assoc] at k
      rwa [comp_entry]
  res T I I' m h := by
    rw [comp_historySupremum, comp_historySupremum]
    have k := res_atPrefix (takes_historyJoin h) (I ≫ idealBase σ (histories X 𝒩 K.A))
    rw [← h.base] at k ⊢
    exact k

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem separated_historyAlgebra : (histories X 𝒩 K.A).IsSeparated :=
  separated_histories ((Admitted.submonad ρ σ).algebra_separated K)

variable (X 𝒩 K) in
/-- **The stages of `Hist K` are algebras and the restrictions are morphisms of algebras.** The
order is componentwise, and so are the suprema (`InverseDiagram.entry_historyJoin_le`). -/
def historyAlgebra : StagedAlgebra ρ σ (historyDiagram X 𝒩 K.A) :=
  (isStagedSup_history X 𝒩 K).stagedAlgebra separated_historyAlgebra

end InverseDiagram

end EffectiveDomainTheory
