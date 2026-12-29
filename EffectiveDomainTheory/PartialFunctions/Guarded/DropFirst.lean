import EffectiveDomainTheory.PartialFunctions.Guarded.CausalParameters
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedHistories

/-!
# Deleting the first entry (§36.5, Proposition 36.14)

`q_D : Hist D → ▷Hist D` deletes the first entry at positive stages and is the map to the terminal
object at stage zero. At a positive stage `next` deletes the last entry, whereas `q_D` deletes the
first.

* `InverseDiagram.dropFirst`: `q_D`. It commutes with truncation, being a morphism of diagrams.
* `InverseDiagram.dropFirst_zero`, `InverseDiagram.dropFirst_succ`: its values.
* `InverseDiagram.prepend_dropFirst`: **`q_D σ_D = id`**.
* `InverseDiagram.dropFirst_historyMap`: `q` commutes with `Hist F`, for a family `F` of monotone
  maps.
* `InverseDiagram.prepend_historyMap`: `σ` commutes with `Hist F` when `F` preserves the least
  element.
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
variable {S T Z : C} {𝒩 : NumeralObject C} {D E : OmegaCat ρ}

namespace InverseDiagram

/-- Truncation of `(a, x₀, …, x_n)` to a positive length truncates `(x₀, …, x_n)`. -/
theorem takes_uncons {b b' : T ⟶ (startAbove 𝒩 D).total} {k : T ⟶ 𝒩.N}
    (h : Takes (b ≫ cons 𝒩 D) (k ≫ 𝒩.succ) (b' ≫ cons 𝒩 D)) :
    Takes (b ≫ abovePrefix 𝒩 D) k (b' ≫ abovePrefix 𝒩 D) := by
  have hk : 𝒩.le.Factors (lift k (b ≫ (startAbove 𝒩 D).stage)) := by
    have k' := h.le
    rwa [cons_len, 𝒩.succ_le_succ_iff] at k'
  obtain ⟨c, hc⟩ := exists_res hk
  have e : b' = c := cons_injective (h.unique (takes_cons hc))
  rw [e]
  exact ((above_res _ _ _).mp hc).1

variable [HasFiniteCoproducts C]

variable (Z 𝒩 D) in
private theorem exists_dropArrow :
    ∃ f : (historyDiagram Z 𝒩 D).total ⟶ (later ρ (historyDiagram Z 𝒩 D)).total,
      single 𝒩 D ▷ Z ≫ f = snd D.carrier Z ≫ laterZero ρ _ ∧
        cons 𝒩 D ▷ Z ≫ f = atPrefix (fst (startAbove 𝒩 D).total Z ≫ abovePrefix 𝒩 D) (snd _ _) ≫
          laterSucc ρ _ :=
  ((prefix_isDisjointUnion 𝒩 D).of_isPullback (firstProjection_pullback Z (single 𝒩 D))
    (firstProjection_pullback Z (cons 𝒩 D))).exists_desc _ _

/-- The arrow of `q_D`. -/
private def dropArrow : (historyDiagram Z 𝒩 D).total ⟶ (later ρ (historyDiagram Z 𝒩 D)).total :=
  (exists_dropArrow Z 𝒩 D).choose

private theorem dropArrow_single (x : T ⟶ D.carrier) (z : T ⟶ Z) :
    atPrefix (x ≫ single 𝒩 D) z ≫ dropArrow = z ≫ laterZero ρ _ := by
  have k := congrArg (lift x z ≫ ·) (exists_dropArrow Z 𝒩 D).choose_spec.1
  rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, lift_snd] at k
  exact k

private theorem dropArrow_cons (b : T ⟶ (startAbove 𝒩 D).total) (z : T ⟶ Z) :
    atPrefix (b ≫ cons 𝒩 D) z ≫ dropArrow =
      atPrefix (b ≫ abovePrefix 𝒩 D) z ≫ laterSucc ρ _ := by
  have k := congrArg (lift b z ≫ ·) (exists_dropArrow Z 𝒩 D).choose_spec.2
  rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, comp_atPrefix, lift_fst_assoc,
    lift_snd] at k
  exact k

omit [HasFiniteCoproducts C] in
/-- An element of `Hist D` is locally a single entry or an entry followed by a prefix. -/
theorem history_cases (a : T ⟶ (historyDiagram Z 𝒩 D).total) {Γ : C} {f g : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ D.carrier) (z : S ⟶ Z),
      e ≫ a = atPrefix (x ≫ single 𝒩 D) z → e ≫ f = e ≫ g)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ (startAbove 𝒩 D).total) (z : S ⟶ Z),
      e ≫ a = atPrefix (b ≫ cons 𝒩 D) z → e ≫ f = e ≫ g) : f = g := by
  refine (prefix_isDisjointUnion 𝒩 D).hom_ext_cases (prefixOf a) (fun S e x hx => ?_)
    fun S e b hb => ?_
  · refine h₁ e x ((e ≫ a) ≫ (historyDiagram Z 𝒩 D).base) ?_
    rw [← hx, comp_prefixOf, atPrefix_eta]
  · refine h₂ e b ((e ≫ a) ≫ (historyDiagram Z 𝒩 D).base) ?_
    rw [← hb, comp_prefixOf, atPrefix_eta]

private theorem dropArrow_stage (a : T ⟶ (historyDiagram Z 𝒩 D).total) :
    (a ≫ dropArrow) ≫ (later ρ (historyDiagram Z 𝒩 D)).stage =
      a ≫ (historyDiagram Z 𝒩 D).stage := by
  refine history_cases a (fun S e x z h => ?_) fun S e b z h => ?_
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h, dropArrow_single, laterZero_stage,
      atPrefix_stage, single_len]
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h, dropArrow_cons, laterSucc_stage,
      atPrefix_stage, atPrefix_stage, cons_len, Category.assoc b, abovePrefix_len]

private theorem dropArrow_base (a : T ⟶ (historyDiagram Z 𝒩 D).total) :
    (a ≫ dropArrow) ≫ (later ρ (historyDiagram Z 𝒩 D)).base =
      a ≫ (historyDiagram Z 𝒩 D).base := by
  refine history_cases a (fun S e x z h => ?_) fun S e b z h => ?_
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h, dropArrow_single, laterZero_base,
      atPrefix_base]
  · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h, dropArrow_cons, laterSucc_base,
      atPrefix_base, atPrefix_base]

private theorem dropArrow_natural {a a' : T ⟶ (historyDiagram Z 𝒩 D).total} {m : T ⟶ 𝒩.N}
    (h : (historyDiagram Z 𝒩 D).Res a m a') :
    (later ρ (historyDiagram Z 𝒩 D)).Res (a ≫ dropArrow) m (a' ≫ dropArrow) := by
  obtain ⟨w, hw⟩ := exists_res (A := later ρ (historyDiagram Z 𝒩 D)) (a := a ≫ dropArrow) (m := m)
    (by rw [dropArrow_stage]; exact h.le)
  suffices e : a' ≫ dropArrow = w by rw [e]; exact hw
  refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) fun S e k hk => ?_
  · have h₁ := later_zero ρ (w := e ≫ w) (by rw [Category.assoc, hw.stage, he])
    have h₂ := later_zero ρ (w := e ≫ a' ≫ dropArrow) (by
      rw [Category.assoc, dropArrow_stage, h.stage, he])
    have h₃ : (a' ≫ dropArrow) ≫ (later ρ (historyDiagram Z 𝒩 D)).base =
        w ≫ (later ρ (historyDiagram Z 𝒩 D)).base := by
      rw [dropArrow_base, hw.base, dropArrow_base, h.base]
    rw [h₁, h₂, Category.assoc e _ (later ρ (historyDiagram Z 𝒩 D)).base,
      Category.assoc e _ (later ρ (historyDiagram Z 𝒩 D)).base, h₃]
  · have hr := h.comp e
    rw [hk] at hr
    have hr' := (history_res _ _ _).mp hr
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hr.le
    obtain ⟨b, hb, -⟩ := exists_eq_cons (w := prefixOf (e ≫ a)) (n := j) (by
      rw [prefixOf_len, hj])
    obtain ⟨b', hb', -⟩ := exists_eq_cons (w := prefixOf (e ≫ a')) (n := k) hr'.1.len
    have ea : e ≫ a = atPrefix (b ≫ cons 𝒩 D) ((e ≫ a) ≫ (historyDiagram Z 𝒩 D).base) := by
      rw [hb, atPrefix_eta]
    have ea' : e ≫ a' = atPrefix (b' ≫ cons 𝒩 D) ((e ≫ a) ≫ (historyDiagram Z 𝒩 D).base) := by
      rw [hb', ← hr'.2, atPrefix_eta]
    have t : Takes (b ≫ cons 𝒩 D) (k ≫ 𝒩.succ) (b' ≫ cons 𝒩 D) := by
      rw [hb, hb']
      exact hr'.1
    have k₁ := later_res_inr ρ (res_atPrefix (takes_uncons t)
      ((e ≫ a) ≫ (historyDiagram Z 𝒩 D).base))
    rw [← dropArrow_cons, ← dropArrow_cons, ← ea, ← ea'] at k₁
    have k₂ := hw.comp e
    rw [hk, ← Category.assoc] at k₂
    rw [← Category.assoc]
    exact k₁.unique k₂

variable (Z 𝒩 D) in
/-- **`q_D : Hist D → ▷Hist D`** deletes the first entry at positive stages, and is the map to the
terminal object at stage zero. -/
def dropFirst : historyDiagram Z 𝒩 D ⟶ later ρ (historyDiagram Z 𝒩 D) where
  arrow := dropArrow
  stage := by
    have k := dropArrow_stage (𝟙 (historyDiagram Z 𝒩 D).total)
    rwa [Category.id_comp, Category.id_comp] at k
  base := by
    have k := dropArrow_base (𝟙 (historyDiagram Z 𝒩 D).total)
    rwa [Category.id_comp, Category.id_comp] at k
  natural _ _ _ _ h := dropArrow_natural h

/-- `q_D(x₀) = *`. -/
theorem dropFirst_zero (x : T ⟶ D.carrier) (z : T ⟶ Z) :
    atPrefix (x ≫ single 𝒩 D) z ≫ (dropFirst Z 𝒩 D).arrow = z ≫ laterZero ρ _ :=
  dropArrow_single x z

/-- **`q_D(a, x₀, …, x_n) = (x₀, …, x_n)`.** -/
theorem dropFirst_succ (b : T ⟶ (startAbove 𝒩 D).total) (z : T ⟶ Z) :
    atPrefix (b ≫ cons 𝒩 D) z ≫ (dropFirst Z 𝒩 D).arrow =
      atPrefix (b ≫ abovePrefix 𝒩 D) z ≫ laterSucc ρ _ := dropArrow_cons b z

/-- Morphisms out of `▷A` are determined by their values at stage zero and at positive stages. -/
theorem later_hom_ext {A B : InverseDiagram 𝒩 Z} {f g : later ρ A ⟶ B}
    (h₁ : laterZero ρ A ≫ f.arrow = laterZero ρ A ≫ g.arrow)
    (h₂ : laterSucc ρ A ≫ f.arrow = laterSucc ρ A ≫ g.arrow) : f = g :=
  hom_ext ((later_isDisjointUnion ρ A).hom_ext h₁ h₂)

omit [HasFiniteCoproducts C] in
/-- Morphisms out of `Hist D` are determined by their values at single entries and at prefixes
`(a, x₀, …, x_n)`. -/
theorem history_hom_ext {B : InverseDiagram 𝒩 Z} {f g : historyDiagram Z 𝒩 D ⟶ B}
    (h₁ : ∀ ⦃T : C⦄ (x : T ⟶ D.carrier) (z : T ⟶ Z),
      atPrefix (x ≫ single 𝒩 D) z ≫ f.arrow = atPrefix (x ≫ single 𝒩 D) z ≫ g.arrow)
    (h₂ : ∀ ⦃T : C⦄ (b : T ⟶ (startAbove 𝒩 D).total) (z : T ⟶ Z),
      atPrefix (b ≫ cons 𝒩 D) z ≫ f.arrow = atPrefix (b ≫ cons 𝒩 D) z ≫ g.arrow) : f = g := by
  refine hom_ext (history_cases (𝟙 _) (fun S e x z h => ?_) fun S e b z h => ?_)
  · rw [Category.comp_id] at h
    rw [h, h₁]
  · rw [Category.comp_id] at h
    rw [h, h₂]

section Least

variable {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)

/-- **`q_D σ_D = id`.** -/
@[reassoc] theorem prepend_dropFirst :
    prepend Z 𝒩 hb ≫ dropFirst Z 𝒩 D = 𝟙 (later ρ (historyDiagram Z 𝒩 D)) := by
  refine later_hom_ext ?_ ?_
  · have k := prepend_zero (𝒩 := 𝒩) hb (𝟙 Z)
    rw [Category.id_comp] at k
    rw [comp_arrow, ← Category.assoc, k, dropFirst_zero, Category.id_comp]
    exact (Category.comp_id _).symm
  · have k := prepend_succ (𝒩 := 𝒩) hb (𝟙 (historyDiagram Z 𝒩 D).total)
    rw [Category.id_comp, Category.id_comp] at k
    rw [comp_arrow, ← Category.assoc, k, consLeast, dropFirst_succ, aboveAt_prefix]
    have e := atPrefix_eta (𝟙 (historyDiagram Z 𝒩 D).total)
    rw [Category.id_comp] at e
    rw [e, Category.id_comp]
    exact (Category.comp_id _).symm

end Least

/-! ## Entrywise maps -/

section Entrywise

variable (F : D.carrier ⊗ Z ⟶ E.carrier) (hF : IsMonotoneOver F)

omit [HasFiniteCoproducts C] in
/-- `(Hist F)(x)_i = F(x_i)`. -/
theorem entry_outputs_historyMap (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) (i : T ⟶ 𝒩.N) :
    entry (outputs (historyMap F hF) w z) i = lift (entry w i) z ≫ F := by
  rw [entry_outputs_cut, lastOutput_historyMap, (takes_cutPrefix w i).last, entry_min]

omit [HasFiniteCoproducts C] in
theorem outputs_historyMap_single (x : T ⟶ D.carrier) (z : T ⟶ Z) :
    outputs (historyMap (𝒩 := 𝒩) F hF) (x ≫ single 𝒩 D) z = (lift x z ≫ F) ≫ single 𝒩 E := by
  have h := eq_single (w := outputs (historyMap (𝒩 := 𝒩) F hF) (x ≫ single 𝒩 D) z) (by
    rw [outputs_len, single_len])
  rw [h, headOf, entry_outputs_historyMap, ← headOf, single_head]

omit [HasFiniteCoproducts C] in
/-- `Hist F` of `(a, x₀, …, x_n)` is `F(a)` followed by `Hist F` of `(x₀, …, x_n)`. -/
theorem outputs_historyMap_cons (b : T ⟶ (startAbove 𝒩 D).total) (z : T ⟶ Z) :
    ∃ b' : T ⟶ (startAbove 𝒩 E).total,
      outputs (historyMap F hF) (b ≫ cons 𝒩 D) z = b' ≫ cons 𝒩 E ∧
        b' ≫ abovePrefix 𝒩 E = outputs (historyMap F hF) (b ≫ abovePrefix 𝒩 D) z ∧
          b' ≫ (startAbove 𝒩 E).base = lift (b ≫ (startAbove 𝒩 D).base) z ≫ F := by
  have hle : E.relates (lift (b ≫ (startAbove 𝒩 D).base) z ≫ F)
      (headOf (outputs (historyMap F hF) (b ≫ abovePrefix 𝒩 D) z)) := by
    rw [headOf, entry_outputs_historyMap]
    exact hF _ _ _ (above_le b)
  refine ⟨aboveAt _ _ hle, prefix_ext_cons ?_ ?_ fun S e i _ => ?_, aboveAt_prefix _ _ _,
    aboveAt_base _ _ _⟩
  · rw [outputs_len, cons_len, cons_len, ← abovePrefix_len, ← abovePrefix_len, aboveAt_prefix_assoc,
      outputs_len]
    simp only [Category.assoc]
  · rw [headOf, entry_outputs_historyMap, ← headOf, cons_head, cons_head, aboveAt_base]
  · rw [comp_outputs, entry_outputs_historyMap, ← Category.assoc, ← Category.assoc, cons_succ,
      cons_succ, Category.assoc e (aboveAt _ _ hle), aboveAt_prefix, comp_outputs,
      entry_outputs_historyMap, Category.assoc]

/-- **`q` commutes with `Hist F`.** -/
theorem dropFirst_historyMap :
    historyMap F hF ≫ dropFirst Z 𝒩 E = dropFirst Z 𝒩 D ≫ laterMap ρ (historyMap F hF) := by
  refine history_hom_ext (fun T x z => ?_) fun T b z => ?_
  · rw [comp_arrow, comp_arrow, ← Category.assoc, ← Category.assoc, atPrefix_comp,
      outputs_historyMap_single, dropFirst_zero, dropFirst_zero, Category.assoc, laterZero_map]
  · obtain ⟨b', h₁, h₂, -⟩ := outputs_historyMap_cons F hF b z
    rw [comp_arrow, comp_arrow, ← Category.assoc, ← Category.assoc, atPrefix_comp, h₁,
      dropFirst_succ, dropFirst_succ, h₂, Category.assoc, laterSucc_map, ← Category.assoc,
      atPrefix_comp]

variable {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)
variable {c : 𝟙_ C ⟶ E.carrier} (hc : ∀ ⦃T : C⦄ (a : T ⟶ E.carrier), E.relates (toUnit T ≫ c) a)

/-- **`σ` commutes with `Hist F` when `F` preserves the least element.** -/
theorem prepend_historyMap
    (h : ∀ ⦃T : C⦄ (z : T ⟶ Z), lift (toUnit T ≫ b) z ≫ F = toUnit T ≫ c) :
    laterMap ρ (historyMap F hF) ≫ prepend Z 𝒩 hc = prepend Z 𝒩 hb ≫ historyMap F hF := by
  refine later_hom_ext ?_ ?_
  · have k := prepend_zero (𝒩 := 𝒩) hb (𝟙 Z)
    have k' := prepend_zero (𝒩 := 𝒩) hc (𝟙 Z)
    rw [Category.id_comp] at k k'
    rw [comp_arrow, comp_arrow, ← Category.assoc, laterZero_map, k', ← Category.assoc, k,
      atPrefix_comp, outputs_historyMap_single, h]
  · have k := prepend_succ (𝒩 := 𝒩) hb (𝟙 (historyDiagram Z 𝒩 D).total)
    rw [Category.id_comp, Category.id_comp] at k
    obtain ⟨b', h₁, h₂, h₃⟩ := outputs_historyMap_cons F hF
      (aboveAt (prefixOf (𝟙 (historyDiagram Z 𝒩 D).total)) _ (hb _)) (historyDiagram Z 𝒩 D).base
    rw [aboveAt_prefix] at h₂
    rw [aboveAt_base, h] at h₃
    have h₁' : outputs (historyMap F hF)
        (consLeast hb (prefixOf (𝟙 (historyDiagram Z 𝒩 D).total))) (historyDiagram Z 𝒩 D).base =
          b' ≫ cons 𝒩 E := h₁
    have e : prefixOf (historyMap (𝒩 := 𝒩) F hF).arrow = outputs (historyMap F hF)
        (prefixOf (𝟙 (historyDiagram Z 𝒩 D).total)) (historyDiagram Z 𝒩 D).base := by
      have e' := atPrefix_eta (𝟙 (historyDiagram Z 𝒩 D).total)
      rw [Category.id_comp] at e'
      rw [outputs, e', Category.id_comp]
    rw [comp_arrow, comp_arrow, ← Category.assoc, laterSucc_map, prepend_succ, ← Category.assoc, k,
      atPrefix_comp, h₁', (historyMap F hF).base, consLeast]
    refine congrArg (fun t => atPrefix (t ≫ cons 𝒩 E) _) (above_ext ?_ ?_)
    · rw [aboveAt_prefix, h₂, e]
    · rw [aboveAt_base, h₃]

end Entrywise

end InverseDiagram

end EffectiveDomainTheory
