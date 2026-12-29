import EffectiveDomainTheory.PartialFunctions.Guarded.DropFirst
import EffectiveDomainTheory.PartialFunctions.Guarded.FinitaryMaps
import EffectiveDomainTheory.PartialFunctions.Guarded.ValueDelays

/-!
# Delays with Scott-continuous prefix maps (§36.5, Proposition 36.14)

A morphism `ℓ : ▷Hist D → Hist E` is a map from the terminal object at stage zero and a map from
prefixes `(x₀, …, x_n)` to prefixes `(y₀, …, y_{n+1})` at stage `n + 1`.

* `InverseDiagram.delayOutputs ℓ`: the maps at positive stages.
* `InverseDiagram.HasScottStages ℓ`: **they preserve the suprema of ideals of prefixes**. At stage
  zero there is nothing to require, the source being terminal.
* `InverseDiagram.HasScottStages.dropFirst`: if `ℓ` has this property, then `ℓ q` has
  Scott-continuous prefix maps.
* `InverseDiagram.HasScottPrefixes.prepend`: if `B` has Scott-continuous prefix maps, then `B σ` has
  this property.
* `InverseDiagram.lastOutput_delay_prepend_zero`, `InverseDiagram.lastOutput_delay_prepend_succ`:
  the values of `σ next`.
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

/-! ## The order of prefixes and first entries -/

theorem len_of_relates {w w' : T ⟶ 𝒩.Prefix D} (h : (𝒩.prefixOrder D).relates w w') :
    w ≫ 𝒩.len D = w' ≫ 𝒩.len D := ((𝒩.prefixOrder_relates _ _ _).mp h).1

/-- The order of prefixes `(a, x₀, …, x_n)` is componentwise. -/
theorem cons_relates (b b' : T ⟶ (startAbove 𝒩 D).total) :
    (𝒩.prefixOrder D).relates (b ≫ cons 𝒩 D) (b' ≫ cons 𝒩 D) ↔
      D.relates (b ≫ (startAbove 𝒩 D).base) (b' ≫ (startAbove 𝒩 D).base) ∧
        (𝒩.prefixOrder D).relates (b ≫ abovePrefix 𝒩 D) (b' ≫ abovePrefix 𝒩 D) := by
  rw [𝒩.prefixOrder_relates, 𝒩.prefixOrder_relates]
  constructor
  · intro ⟨hl, he⟩
    refine ⟨?_, ?_, fun S e i => ?_⟩
    · have k := he (𝟙 T) (𝒩.zeroAt T)
      rw [Category.id_comp, Category.id_comp] at k
      rw [← cons_head, ← cons_head]
      exact k
    · rw [cons_len, cons_len] at hl
      rw [Category.assoc, Category.assoc, abovePrefix_len]
      exact (cancel_mono 𝒩.succ).mp hl
    · have k := he e (i ≫ 𝒩.succ)
      rw [← Category.assoc, ← Category.assoc, cons_succ, cons_succ] at k
      rwa [← Category.assoc, ← Category.assoc]
  · intro ⟨h₀, hl, he⟩
    refine ⟨?_, fun S e i => ?_⟩
    · rw [cons_len, cons_len, ← abovePrefix_len, ← Category.assoc, ← Category.assoc, hl]
    · refine relates_of_cases D i (fun V d hd => ?_) fun V d k hk => ?_
      · rw [comp_entry, comp_entry, hd, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← Category.assoc]
        change D.relates (headOf _) (headOf _)
        rw [cons_head, cons_head]
        simpa only [Category.assoc] using D.reindex (d ≫ e) h₀
      · rw [comp_entry, comp_entry, hk, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← Category.assoc, cons_succ, cons_succ]
        have k' := he (d ≫ e) k
        simpa only [Category.assoc] using k'

/-- A prefix comparable with `(a, x₀, …, x_n)` has a first entry followed by a prefix. -/
theorem exists_cons_of_len {w : T ⟶ 𝒩.Prefix D} {b : T ⟶ (startAbove 𝒩 E).total}
    (h : w ≫ 𝒩.len D = (b ≫ cons 𝒩 E) ≫ 𝒩.len E) :
    ∃ c : T ⟶ (startAbove 𝒩 D).total, w = c ≫ cons 𝒩 D := by
  rw [cons_len] at h
  obtain ⟨c, hc, -⟩ := exists_eq_cons h
  exact ⟨c, hc.symm⟩

/-- An inequality may be checked on single entries and on entries followed by a prefix. -/
theorem prefix_relates_cases (w : T ⟶ 𝒩.Prefix D) {x y : T ⟶ E.carrier}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ D.carrier), e ≫ w = a ≫ single 𝒩 D →
      E.relates (e ≫ x) (e ≫ y))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ (startAbove 𝒩 D).total), e ≫ w = b ≫ cons 𝒩 D →
      E.relates (e ≫ x) (e ≫ y)) : E.relates x y := by
  refine (prefix_isDisjointUnion 𝒩 D).cases w (fun S e a ha => ?_) fun S e b hb => ?_
  · rw [comp_lift]
    exact h₁ e a ha
  · rw [comp_lift]
    exact h₂ e b hb

theorem consLeast_mono {b : 𝟙_ C ⟶ D.carrier}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)
    {w w' : T ⟶ 𝒩.Prefix D} (h : (𝒩.prefixOrder D).relates w w') :
    (𝒩.prefixOrder D).relates (consLeast hb w) (consLeast hb w') := by
  refine (cons_relates _ _).mpr ⟨?_, ?_⟩
  · rw [aboveAt_base, aboveAt_base]
    exact D.refl _
  · rwa [aboveAt_prefix, aboveAt_prefix]

/-- The arrow `(x₀, …, x_n) ↦ (⊥, x₀, …, x_n)`. -/
private def consArrow {b : 𝟙_ C ⟶ D.carrier}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a) :
    𝒩.Prefix D ⟶ 𝒩.Prefix D := consLeast hb (𝟙 _)

private theorem comp_consArrow {b : 𝟙_ C ⟶ D.carrier}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a) {T : C}
    (w : T ⟶ 𝒩.Prefix D) : w ≫ consArrow hb = consLeast hb w := by
  rw [consArrow, comp_consLeast, Category.comp_id]

/-- Deleting the first entry of a prefix; single entries are unchanged. -/
private theorem exists_tailArrow (𝒩 : NumeralObject C) (D : OmegaCat ρ) :
    ∃ f : 𝒩.Prefix D ⟶ 𝒩.Prefix D, single 𝒩 D ≫ f = single 𝒩 D ∧
      cons 𝒩 D ≫ f = abovePrefix 𝒩 D := (prefix_isDisjointUnion 𝒩 D).exists_desc _ _

private def tailArrow (𝒩 : NumeralObject C) (D : OmegaCat ρ) : 𝒩.Prefix D ⟶ 𝒩.Prefix D :=
  (exists_tailArrow 𝒩 D).choose

private theorem single_tail (a : T ⟶ D.carrier) :
    (a ≫ single 𝒩 D) ≫ tailArrow 𝒩 D = a ≫ single 𝒩 D := by
  rw [Category.assoc, tailArrow, (exists_tailArrow 𝒩 D).choose_spec.1]

private theorem cons_tail (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ cons 𝒩 D) ≫ tailArrow 𝒩 D = b ≫ abovePrefix 𝒩 D := by
  rw [Category.assoc, tailArrow, (exists_tailArrow 𝒩 D).choose_spec.2]

private theorem tail_mono {w w' : T ⟶ 𝒩.Prefix D} (h : (𝒩.prefixOrder D).relates w w') :
    (𝒩.prefixOrder D).relates (w ≫ tailArrow 𝒩 D) (w' ≫ tailArrow 𝒩 D) := by
  refine prefix_relates_cases w (fun S e a ha => ?_) fun S e b hb => ?_
  · have hl := len_of_relates ((𝒩.prefixOrder D).reindex e h)
    rw [ha, single_len] at hl
    have k := (𝒩.prefixOrder D).reindex e h
    rw [← Category.assoc, ← Category.assoc, ha, eq_single hl.symm, single_tail, single_tail, ← ha,
      ← eq_single hl.symm]
    exact k
  · have k := (𝒩.prefixOrder D).reindex e h
    obtain ⟨c, hc⟩ := exists_cons_of_len ((len_of_relates k).symm.trans (by rw [hb]))
    rw [hb, hc] at k
    rw [← Category.assoc, ← Category.assoc, hb, hc, cons_tail, cons_tail]
    exact ((cons_relates _ _).mp k).2

/-! ## Scott-continuous stages -/

variable [HasFiniteCoproducts C]

section Stages

variable (ℓ : later ρ (historyDiagram Z 𝒩 D) ⟶ historyDiagram Z 𝒩 E)

/-- The map of `ℓ : ▷Hist D → Hist E` at the positive stages, from prefixes `(x₀, …, x_n)` to
prefixes `(y₀, …, y_{n+1})`. -/
def delayOutputs (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) : T ⟶ 𝒩.Prefix E :=
  prefixOf ((atPrefix w z ≫ laterSucc ρ _) ≫ ℓ.arrow)

theorem comp_delayOutputs (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) :
    e ≫ delayOutputs ℓ w z = delayOutputs ℓ (e ≫ w) (e ≫ z) := by
  rw [delayOutputs, delayOutputs, comp_prefixOf, ← Category.assoc, ← Category.assoc, comp_atPrefix]

/-- **The stage maps of `ℓ` are Scott continuous**: at positive stages they preserve the suprema of
ideals of prefixes, internally in the length and in parameters. At stage zero the source is
terminal. -/
def HasScottStages : Prop :=
  ∀ ⦃T : C⦄ (I : T ⟶ (Ideal.obj (𝒩.prefixOrder D)).carrier) (s : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z),
    IsIdealSup _ I s → ∀ ⦃S : C⦄ (e : S ⟶ T) (v : S ⟶ 𝒩.Prefix E),
      (𝒩.prefixOrder E).relates (delayOutputs ℓ (e ≫ s) (e ≫ z)) v ↔
        ∀ ⦃V : C⦄ (d : V ⟶ S) (w : V ⟶ 𝒩.Prefix D),
          Ideal.Mem (𝒩.prefixOrder D) w (d ≫ e ≫ I) →
            (𝒩.prefixOrder E).relates (delayOutputs ℓ w (d ≫ e ≫ z)) (d ≫ v)

variable {ℓ}

theorem HasScottStages.mono (h : HasScottStages ℓ) {w w' : T ⟶ 𝒩.Prefix D} (z : T ⟶ Z)
    (hw : (𝒩.prefixOrder D).relates w w') :
    (𝒩.prefixOrder E).relates (delayOutputs ℓ w z) (delayOutputs ℓ w' z) := by
  have k := (h _ w' z (isIdealSup_yoneda (𝒩.prefixOrder D) w') (𝟙 T) (delayOutputs ℓ w' z)).mp (by
    rw [Category.id_comp, Category.id_comp]
    exact (𝒩.prefixOrder _).refl _) (𝟙 T) w (by
      rw [Category.id_comp, Category.id_comp, Ideal.mem_yoneda]
      exact hw)
  simpa only [Category.id_comp] using k

theorem outputs_dropFirst_single (a : T ⟶ D.carrier) (z : T ⟶ Z) :
    outputs (dropFirst Z 𝒩 D ≫ ℓ) (a ≫ single 𝒩 D) z =
      prefixOf ((z ≫ laterZero ρ _) ≫ ℓ.arrow) := by
  rw [outputs, comp_arrow, ← Category.assoc, dropFirst_zero]

theorem outputs_dropFirst_cons (b : T ⟶ (startAbove 𝒩 D).total) (z : T ⟶ Z) :
    outputs (dropFirst Z 𝒩 D ≫ ℓ) (b ≫ cons 𝒩 D) z =
      delayOutputs ℓ (b ≫ abovePrefix 𝒩 D) z := by
  rw [outputs, comp_arrow, ← Category.assoc, dropFirst_succ, delayOutputs]

/-- `ℓ q` is monotone on prefixes. -/
theorem HasScottStages.dropFirst_mono (h : HasScottStages ℓ) {w w' : T ⟶ 𝒩.Prefix D} (z : T ⟶ Z)
    (hw : (𝒩.prefixOrder D).relates w w') : (𝒩.prefixOrder E).relates
      (outputs (dropFirst Z 𝒩 D ≫ ℓ) w z) (outputs (dropFirst Z 𝒩 D ≫ ℓ) w' z) := by
  refine prefix_relates_cases w (fun S e a ha => ?_) fun S e b hb => ?_
  · have hl := len_of_relates ((𝒩.prefixOrder D).reindex e hw)
    rw [ha, single_len] at hl
    rw [comp_outputs, comp_outputs, ha, eq_single hl.symm, outputs_dropFirst_single,
      outputs_dropFirst_single]
    exact (𝒩.prefixOrder _).refl _
  · have k := (𝒩.prefixOrder D).reindex e hw
    obtain ⟨c, hc⟩ := exists_cons_of_len ((len_of_relates k).symm.trans (by rw [hb]))
    rw [hb, hc] at k
    rw [comp_outputs, comp_outputs, hb, hc, outputs_dropFirst_cons, outputs_dropFirst_cons]
    exact h.mono _ ((cons_relates _ _).mp k).2

end Stages

/-! ## The values of `σ next` -/

section Prepend

variable {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)

theorem lastOutput_delay_prepend_zero (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z)
    (hw : w ≫ 𝒩.len D = 𝒩.zeroAt T) :
    lastOutput (delayOf (prepend Z 𝒩 hb)) w z = toUnit T ≫ b := by
  rw [lastOutput_delay_zero _ w z hw, delayPoint_prepend, ← Category.assoc,
    toUnit_unique (z ≫ toUnit Z) (toUnit T)]

theorem lastOutput_delay_prepend_succ (w : T ⟶ 𝒩.Prefix D) (z : T ⟶ Z) {n : T ⟶ 𝒩.N}
    (hw : w ≫ 𝒩.len D = n ≫ 𝒩.succ) :
    lastOutput (delayOf (prepend Z 𝒩 hb)) w z = entry w n := by
  have t := takes_cutPrefix_of_le w (i := n) (by
    rw [hw]
    exact 𝒩.le_succ (𝒩.le_refl n))
  rw [lastOutput_delay_succ _ z hw t, lastValue, prepend_succ, prefixOf_atPrefix, consLeast_last,
    prefixOf_atPrefix, t.last]

end Prepend

/-! ## Transfer along `q` and `σ` -/

omit [HasFiniteCoproducts C] in
/-- The supremum of the image of an ideal under a monotone family `f`, when `t` bounds the images
exactly as it should. -/
theorem exists_imageSup {P Q : OmegaCat ρ} (f : P.carrier ⟶ Q.carrier)
    (hf : ∀ ⦃T : C⦄ {x y : T ⟶ P.carrier}, P.relates x y → Q.relates (x ≫ f) (y ≫ f))
    (I : T ⟶ (Ideal.obj P).carrier) (t : T ⟶ Q.carrier)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (v : S ⟶ Q.carrier), Q.relates (e ≫ t) v ↔
      ∀ ⦃V : C⦄ (d : V ⟶ S) (x : V ⟶ P.carrier), Ideal.Mem P x (d ≫ e ≫ I) →
        Q.relates (x ≫ f) (d ≫ v)) :
    ∃ J : T ⟶ (Ideal.obj Q).carrier, IsIdealSup Q J t ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ Q.carrier), Ideal.Mem Q q (e ≫ J) ↔ Locally S fun V d =>
        ∃ x : V ⟶ P.carrier, Ideal.Mem P x (d ≫ e ≫ I) ∧ Q.relates (d ≫ q) (x ≫ f) := by
  obtain ⟨J, hJ⟩ := exists_imageIdeal (Z := 𝟙_ C) (fst P.carrier _ ≫ f) (fun V x y z hxy => by
    rw [lift_fst_assoc, lift_fst_assoc]
    exact hf hxy) I (toUnit T)
  simp only [lift_fst_assoc] at hJ
  refine ⟨J, fun S e v => (h e v).trans ⟨fun k V d q hq => ?_, fun k V d x hx => ?_⟩, hJ⟩
  · rw [← Category.assoc, hJ] at hq
    obtain ⟨U, c, hc, x, hx, l⟩ := hq
    have := hc
    refine Q.reflect c (Q.trans l ?_)
    have k' := k (c ≫ d) x (by simpa only [Category.assoc] using hx)
    rwa [Category.assoc] at k'
  · refine k d _ ?_
    rw [← Category.assoc, hJ]
    refine Locally.here ⟨x, by simpa only [Category.id_comp, Category.assoc] using hx, ?_⟩
    rw [Category.id_comp]
    exact Q.refl _

variable {K L : OmegaCat ρ}

/-- **If `ℓ : ▷Hist D → Hist E` has Scott-continuous stage maps, then `ℓ q` has Scott-continuous
prefix maps.** -/
theorem HasScottStages.dropFirst
    {ℓ : later ρ (historyDiagram Z 𝒩 (Ideal.obj K)) ⟶ historyDiagram Z 𝒩 (Ideal.obj L)}
    (h : HasScottStages ℓ) : HasScottPrefixes (dropFirst Z 𝒩 (Ideal.obj K) ≫ ℓ) := by
  intro T I s z hs S e v
  constructor
  · intro k V d w hw
    have k' := (𝒩.prefixOrder (Ideal.obj L)).reindex d k
    rw [comp_outputs] at k'
    exact (𝒩.prefixOrder (Ideal.obj L)).trans (h.dropFirst_mono _ ((hs.comp e).le d w hw)) k'
  · intro k
    refine prefix_relates_cases (E := 𝒩.prefixOrder (Ideal.obj L)) (e ≫ s) (fun S' e' a ha => ?_)
      fun S' e' b hb => ?_
    · -- at stage zero both sides are the constant value
      obtain ⟨V, d, hd, w, hw⟩ := Ideal.inhabited _ (e' ≫ e ≫ I)
      have := hd
      refine (𝒩.prefixOrder (Ideal.obj L)).reflect d ?_
      have hl := len_of_relates ((hs.comp (e' ≫ e)).le d w (by
        simpa only [Category.assoc] using hw))
      rw [Category.assoc e', ha, Category.assoc d, single_len, comp_zeroAt] at hl
      have k' := k (d ≫ e') w (by simpa only [Category.assoc] using hw)
      rw [eq_single hl, outputs_dropFirst_single] at k'
      rw [comp_outputs e', ha, outputs_dropFirst_single, comp_prefixOf]
      simpa only [Category.assoc] using k'
    · -- at positive stages use the ideal of the tails
      have hs' := hs.comp (e' ≫ e)
      rw [Category.assoc e' e s, hb] at hs'
      have hT : ∀ ⦃S₁ : C⦄ (e₁ : S₁ ⟶ S') (u : S₁ ⟶ 𝒩.Prefix (Ideal.obj K)),
          (𝒩.prefixOrder (Ideal.obj K)).relates (e₁ ≫ b ≫ abovePrefix 𝒩 (Ideal.obj K)) u ↔
            ∀ ⦃V : C⦄ (d : V ⟶ S₁) (w : V ⟶ 𝒩.Prefix (Ideal.obj K)),
              Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ e₁ ≫ (e' ≫ e) ≫ I) →
                (𝒩.prefixOrder (Ideal.obj K)).relates (w ≫ tailArrow 𝒩 (Ideal.obj K)) (d ≫ u) := by
        intro S₁ e₁ u
        constructor
        · intro l V d w hw
          have l₁ := tail_mono (hs'.le (d ≫ e₁) w (by simpa only [Category.assoc] using hw))
          rw [← Category.assoc _ b, cons_tail] at l₁
          have l₂ := (𝒩.prefixOrder (Ideal.obj K)).reindex d l
          simp only [Category.assoc] at l₁ l₂
          exact (𝒩.prefixOrder (Ideal.obj K)).trans l₁ l₂
        · intro l
          -- compare `s` with `u` preceded by its own first entry
          let c := aboveAt u (headOf u) ((Ideal.obj K).refl _)
          have hc : (𝒩.prefixOrder (Ideal.obj K)).relates (e₁ ≫ b ≫ cons 𝒩 (Ideal.obj K))
              (c ≫ cons 𝒩 (Ideal.obj K)) := (hs' e₁ _).mpr fun V d w hw => by
            have hl := len_of_relates (hs'.le (d ≫ e₁) w (by
              simpa only [Category.assoc] using hw))
            rw [← Category.assoc _ b] at hl
            obtain ⟨a, rfl⟩ := exists_cons_of_len hl
            have l₁ := l d _ hw
            rw [cons_tail] at l₁
            rw [← Category.assoc]
            refine (cons_relates _ _).mpr ⟨?_, ?_⟩
            · rw [Category.assoc d c, aboveAt_base, comp_headOf]
              exact (Ideal.obj K).trans (above_le a) (by
                have k₀ := ((𝒩.prefixOrder_relates _ _ _).mp l₁).2 (𝟙 V) (𝒩.zeroAt V)
                rwa [Category.id_comp, Category.id_comp] at k₀)
            · rwa [Category.assoc d c, aboveAt_prefix]
          rw [← Category.assoc] at hc
          have l₂ := ((cons_relates _ _).mp hc).2
          rwa [aboveAt_prefix, Category.assoc] at l₂
      obtain ⟨J, hJ, mJ⟩ := exists_imageSup (P := 𝒩.prefixOrder (Ideal.obj K))
        (Q := 𝒩.prefixOrder (Ideal.obj K)) (tailArrow 𝒩 (Ideal.obj K)) (fun _ _ _ l => tail_mono l)
        ((e' ≫ e) ≫ I) (b ≫ abovePrefix 𝒩 (Ideal.obj K)) hT
      have k₁ := (h J _ (e' ≫ e ≫ z) hJ (𝟙 S') (e' ≫ v)).mpr fun V d q hq => ?_
      · rw [Category.id_comp, Category.id_comp] at k₁
        rw [comp_outputs e', hb, outputs_dropFirst_cons]
        exact k₁
      · rw [Category.id_comp, mJ] at hq
        obtain ⟨U, c, hc, w, hw, l⟩ := hq
        have := hc
        refine (𝒩.prefixOrder (Ideal.obj L)).reflect c ?_
        have hl := len_of_relates (hs'.le (c ≫ d) w (by
          simpa only [Category.assoc, Category.id_comp] using hw))
        rw [← Category.assoc _ b] at hl
        obtain ⟨a, rfl⟩ := exists_cons_of_len hl
        rw [cons_tail] at l
        have k₂ := k (c ≫ d ≫ e') _ (by simpa only [Category.assoc, Category.id_comp] using hw)
        rw [outputs_dropFirst_cons] at k₂
        rw [comp_delayOutputs]
        refine (𝒩.prefixOrder (Ideal.obj L)).trans (h.mono _ l) ?_
        simpa only [Category.assoc, Category.id_comp] using k₂

variable {b₀ : 𝟙_ C ⟶ (Ideal.obj K).carrier}
variable (hb₀ : ∀ ⦃T : C⦄ (a : T ⟶ (Ideal.obj K).carrier), (Ideal.obj K).relates (toUnit T ≫ b₀) a)

theorem delayOutputs_prepend {E : OmegaCat ρ} (B : Causal Z 𝒩 (Ideal.obj K) E)
    (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z) :
    delayOutputs (prepend Z 𝒩 hb₀ ≫ B) w z = outputs B (consLeast hb₀ w) z := by
  rw [delayOutputs, comp_arrow, ← Category.assoc, prepend_succ, prefixOf_atPrefix, atPrefix_base,
    outputs]

/-- **If `B : Hist D → Hist E` has Scott-continuous prefix maps, then so has `B σ`**, at every
stage. -/
theorem HasScottPrefixes.prepend {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) : HasScottStages (prepend Z 𝒩 hb₀ ≫ B) := by
  intro T I s z hs
  have hc : ∀ {S : C} (w : S ⟶ 𝒩.Prefix (Ideal.obj K)),
      w ≫ consArrow hb₀ = consLeast hb₀ w := comp_consArrow hb₀
  have hT : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ 𝒩.Prefix (Ideal.obj K)),
      (𝒩.prefixOrder (Ideal.obj K)).relates (e ≫ consLeast hb₀ s) u ↔
        ∀ ⦃V : C⦄ (d : V ⟶ S) (w : V ⟶ 𝒩.Prefix (Ideal.obj K)),
          Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ e ≫ I) →
            (𝒩.prefixOrder (Ideal.obj K)).relates (w ≫ consArrow hb₀) (d ≫ u) := by
    intro S e u
    rw [comp_consLeast]
    constructor
    · intro l V d w hw
      have l₂ := (𝒩.prefixOrder (Ideal.obj K)).reindex d l
      rw [comp_consLeast] at l₂
      rw [hc]
      exact (𝒩.prefixOrder (Ideal.obj K)).trans (consLeast_mono hb₀ ((hs.comp e).le d w hw)) l₂
    · intro l
      obtain ⟨V, d, hd, w, hw⟩ := Ideal.inhabited _ (e ≫ I)
      have := hd
      have hl := len_of_relates (l d w hw)
      have hw' := len_of_relates ((hs.comp e).le d w hw)
      rw [hc, consLeast_len, hw'] at hl
      have hl' : u ≫ 𝒩.len _ = ((e ≫ s) ≫ 𝒩.len _) ≫ 𝒩.succ :=
        (cancel_epi d).mp (by simpa only [Category.assoc] using hl.symm)
      obtain ⟨c, rfl, -⟩ := exists_eq_cons hl'
      refine (cons_relates _ _).mpr ⟨?_, ?_⟩
      · rw [aboveAt_base]
        exact hb₀ _
      · rw [aboveAt_prefix]
        refine (hs e _).mpr fun V d w hw => ?_
        have l₁ := l d w hw
        rw [hc, ← Category.assoc] at l₁
        have l₂ := ((cons_relates _ _).mp l₁).2
        rwa [aboveAt_prefix, Category.assoc] at l₂
  obtain ⟨J, hJ, mJ⟩ := exists_imageSup (P := 𝒩.prefixOrder (Ideal.obj K))
    (Q := 𝒩.prefixOrder (Ideal.obj K)) (consArrow hb₀)
    (fun _ _ _ l => by rw [hc, hc]; exact consLeast_mono hb₀ l) I _ hT
  intro S e v
  have k := h J _ z hJ e v
  rw [comp_consLeast] at k
  rw [delayOutputs_prepend]
  refine k.trans ⟨fun k V d w hw => ?_, fun k V d q hq => ?_⟩
  · rw [delayOutputs_prepend]
    refine k d _ ?_
    rw [← Category.assoc, mJ]
    refine Locally.here ⟨w, by simpa only [Category.id_comp, Category.assoc] using hw, ?_⟩
    rw [Category.id_comp, hc]
    exact (𝒩.prefixOrder _).refl _
  · rw [← Category.assoc, mJ] at hq
    obtain ⟨U, c, hc', w, hw, l⟩ := hq
    have := hc'
    refine (𝒩.prefixOrder (Ideal.obj L)).reflect c ?_
    have k₂ := k (c ≫ d) w (by simpa only [Category.assoc] using hw)
    rw [delayOutputs_prepend] at k₂
    rw [comp_outputs]
    rw [hc] at l
    refine (𝒩.prefixOrder (Ideal.obj L)).trans (h.mono _ l) ?_
    simpa only [Category.assoc] using k₂

end InverseDiagram

end EffectiveDomainTheory
