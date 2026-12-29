import EffectiveDomainTheory.PartialFunctions.Guarded.StagedComparison

/-!
# The shift of a constant poset and its ideals (§34.6)

Let `P` be an Ω-category of the base topos. The diagram `▷ΔP` has a point at stage zero and `P` at
every positive stage.

* **Values** (`InverseDiagram.HasVal`): an element of `▷ΔD` at a positive stage has a value in `D`.
  Values are unique and preserved by restriction to a positive stage.
* **The order of `▷ΔP`** (`InverseDiagram.laterConst`, `InverseDiagram.below_laterConst`) compares
  the values.
* **An ideal of `P` is an ideal of `▷ΔP` in the topos of trees** (`InverseDiagram.shiftIdeals`): it
  is everything at stage zero and the given ideal at every positive stage. Principal ideals go to
  principal ideals (`InverseDiagram.yoneda_shiftIdeals`).
* **At stage one these are all the ideals** (`InverseDiagram.existsUnique_stageOne`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [HasFiniteCoproducts C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X D E D₁ D₂ : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Values -/

section Values

variable (ρ) in
/-- `▷ΔD`. -/
abbrev shiftConst (X : C) (𝒩 : NumeralObject C) (D : C) : InverseDiagram 𝒩 X :=
  later ρ (const X 𝒩 D)

/-- `d` is the value of the element `a` of `▷ΔD`, which lies at a positive stage. -/
def HasVal (a : T ⟶ (shiftConst ρ X 𝒩 D).total) (d : T ⟶ D) : Prop :=
  ∃ c : T ⟶ (const X 𝒩 D).total, c ≫ laterSucc ρ (const X 𝒩 D) = a ∧ c ≫ constVal X 𝒩 D = d

variable {a a' : T ⟶ (shiftConst ρ X 𝒩 D).total} {d d' : T ⟶ D}

variable (ρ) in
/-- The element `d` of `▷ΔD` at the stage `k + 1` over `x`. -/
def succElement (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) : T ⟶ (shiftConst ρ X 𝒩 D).total :=
  constElement k x d ≫ laterSucc ρ (const X 𝒩 D)

theorem hasVal_succElement (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    HasVal (succElement ρ k x d) d := ⟨_, rfl, constElement_val k x d⟩

theorem succElement_stage (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    succElement ρ k x d ≫ (shiftConst ρ X 𝒩 D).stage = k ≫ 𝒩.succ := by
  rw [succElement, laterSucc_stage, constElement_stage]

theorem succElement_base (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    succElement ρ k x d ≫ (shiftConst ρ X 𝒩 D).base = x := by
  rw [succElement, laterSucc_base, constElement_base]

theorem comp_constElement (e : S ⟶ T) (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    e ≫ constElement k x d = constElement (e ≫ k) (e ≫ x) (e ≫ d) := by
  apply const_ext
  · rw [Category.assoc, constElement_stage, constElement_stage]
  · rw [Category.assoc, constElement_base, constElement_base]
  · rw [Category.assoc, constElement_val, constElement_val]

theorem comp_succElement (e : S ⟶ T) (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    e ≫ succElement ρ k x d = succElement ρ (e ≫ k) (e ≫ x) (e ≫ d) := by
  rw [succElement, succElement, ← comp_constElement, Category.assoc]

theorem HasVal.comp (h : HasVal a d) (e : S ⟶ T) : HasVal (e ≫ a) (e ≫ d) := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact ⟨e ≫ c, Category.assoc _ _ _, Category.assoc _ _ _⟩

/-- Values are unique. -/
theorem HasVal.unique (h : HasVal a d) (h' : HasVal a d') : d = d' := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨c', hc, rfl⟩ := h'
  rw [(cancel_mono (laterSucc ρ (const X 𝒩 D))).mp hc]

theorem HasVal.exists_stage (h : HasVal a d) :
    ∃ k : T ⟶ 𝒩.N, a ≫ (shiftConst ρ X 𝒩 D).stage = k ≫ 𝒩.succ := by
  obtain ⟨c, rfl, -⟩ := h
  exact ⟨_, laterSucc_stage ρ c⟩

/-- An element with a value is determined by its stage, its base point and its value. -/
theorem HasVal.eq_succElement (h : HasVal a d) {k : T ⟶ 𝒩.N}
    (hk : a ≫ (shiftConst ρ X 𝒩 D).stage = k ≫ 𝒩.succ) :
    a = succElement ρ k (a ≫ (shiftConst ρ X 𝒩 D).base) d := by
  obtain ⟨c, rfl, rfl⟩ := h
  rw [laterSucc_stage] at hk
  have hk' := (cancel_mono 𝒩.succ).mp hk
  rw [succElement, laterSucc_base]
  refine congrArg (· ≫ laterSucc ρ (const X 𝒩 D)) (const_ext ?_ ?_ ?_)
  · rw [constElement_stage, hk']
  · rw [constElement_base]
  · rw [constElement_val]

/-- Every element at a positive stage has a value. -/
theorem exists_hasVal {k : T ⟶ 𝒩.N} (h : a ≫ (shiftConst ρ X 𝒩 D).stage = k ≫ 𝒩.succ) :
    ∃ d, HasVal a d := by
  obtain ⟨c, rfl, -⟩ := later_succ ρ h
  exact ⟨_, c, rfl, rfl⟩

/-- **Restriction to a positive stage preserves the value.** -/
theorem HasVal.res {m : T ⟶ 𝒩.N} (h : HasVal a' d) (hr : (shiftConst ρ X 𝒩 D).Res a m a') :
    HasVal a d := by
  obtain ⟨c', rfl, rfl⟩ := h
  have hm := hr.stage
  rw [laterSucc_stage] at hm
  have hle := hr.le
  rw [← hm] at hle
  obtain ⟨k, hk, -⟩ := 𝒩.exists_pred_of_succ_le hle
  obtain ⟨c, rfl, -⟩ := later_succ ρ hk
  rw [← hm] at hr
  obtain ⟨b, hb, e⟩ := later_res_succ ρ hr
  rw [(cancel_mono (laterSucc ρ (const X 𝒩 D))).mp e]
  exact ⟨c, rfl, (const_res_val hb).symm⟩

/-- An element at stage zero has no value. -/
theorem HasVal.degenerate (h : HasVal a d)
    (h₀ : a ≫ (shiftConst ρ X 𝒩 D).stage = 𝒩.zeroAt T) : Truth.Degenerate ρ T := by
  obtain ⟨k, hk⟩ := h.exists_stage
  exact 𝒩.degenerate_of_zero_eq_succ ρ (h₀.symm.trans hk)

/-- The value of `next c` is that of `c`. -/
theorem hasVal_next {c : T ⟶ (const X 𝒩 D).total}
    (h : HasVal (c ≫ (next ρ (const X 𝒩 D)).arrow) d) : d = c ≫ constVal X 𝒩 D :=
  (h.res (next_res ρ c)).unique ⟨c, rfl, rfl⟩

theorem hasVal_next_succ {c : T ⟶ (const X 𝒩 D).total} {k : T ⟶ 𝒩.N}
    (h : c ≫ (const X 𝒩 D).stage = k ≫ 𝒩.succ) :
    HasVal (c ≫ (next ρ (const X 𝒩 D)).arrow) (c ≫ constVal X 𝒩 D) := by
  obtain ⟨d, hd⟩ := exists_hasVal (ρ := ρ) (a := c ≫ (next ρ (const X 𝒩 D)).arrow) (k := k) (by
    rw [stage_comp, h])
  have e := hasVal_next hd
  rwa [e] at hd

/-- Values under `▷Δf`. -/
theorem HasVal.map (h : HasVal a d) (f : D ⟶ E) :
    HasVal (a ≫ (laterMap ρ (constMap X 𝒩 f)).arrow) (d ≫ f) := by
  obtain ⟨c, rfl, rfl⟩ := h
  refine ⟨c ≫ (constMap X 𝒩 f).arrow, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, laterSucc_map]
  · rw [Category.assoc, Category.assoc, constMap_val]

theorem hasVal_map_iff (f : D ⟶ E) (d : T ⟶ E) :
    HasVal (a ≫ (laterMap ρ (constMap X 𝒩 f)).arrow) d ↔ ∃ q, HasVal a q ∧ d = q ≫ f := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_stage
    rw [stage_comp] at hk
    obtain ⟨q, hq⟩ := exists_hasVal hk
    exact ⟨q, hq, h.unique (hq.map f)⟩
  · rintro ⟨q, hq, rfl⟩
    exact hq.map f

end Values

/-! ## Relations between values -/

section Relations

/-- The relation `R` between the values of two elements, on the total object of the product. -/
def valueSub (R : Subobject (D₁ ⊗ D₂)) :
    Subobject (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂).total :=
  let K₁ := const X 𝒩 D₁
  let K₂ := const X 𝒩 D₂
  let Z := (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂).total
  forallOn ρ (K₁.total ⊗ K₂.total) (implies ρ
    (equalizerSubobject ((fst (K₁.total ⊗ K₂.total) Z ≫ fst K₁.total K₂.total) ≫ laterSucc ρ K₁)
        (snd (K₁.total ⊗ K₂.total) Z ≫ (fst (later ρ K₁) (later ρ K₂)).arrow) ⊓
      equalizerSubobject ((fst (K₁.total ⊗ K₂.total) Z ≫ snd K₁.total K₂.total) ≫ laterSucc ρ K₂)
        (snd (K₁.total ⊗ K₂.total) Z ≫ (snd (later ρ K₁) (later ρ K₂)).arrow))
    (pull (lift ((fst (K₁.total ⊗ K₂.total) Z ≫ fst K₁.total K₂.total) ≫ constVal X 𝒩 D₁)
      ((fst (K₁.total ⊗ K₂.total) Z ≫ snd K₁.total K₂.total) ≫ constVal X 𝒩 D₂)) R))

variable {R : Subobject (D₁ ⊗ D₂)}

theorem factors_valueSub (w : T ⟶ (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂).total) :
    (valueSub R).Factors w ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (d₁ : S ⟶ D₁) (d₂ : S ⟶ D₂),
      HasVal (e ≫ w ≫ (fst (shiftConst ρ X 𝒩 D₁) (shiftConst ρ X 𝒩 D₂)).arrow) d₁ →
        HasVal (e ≫ w ≫ (snd (shiftConst ρ X 𝒩 D₁) (shiftConst ρ X 𝒩 D₂)).arrow) d₂ →
          R.Factors (lift d₁ d₂) := by
  rw [valueSub, holds_forallOn]
  constructor
  · rintro h S e d₁ d₂ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
    have k := (holds_implies ρ _ _ _).mp (h e (lift c₁ c₂)) (𝟙 S)
    rw [Category.id_comp, holds_inf, equalizerSubobject_factors_iff,
      equalizerSubobject_factors_iff, holds_pull, comp_lift] at k
    simp only [← Category.assoc, lift_fst, lift_snd] at k
    refine k ⟨?_, ?_⟩
    · rw [h₁, Category.assoc]
    · rw [h₂, Category.assoc]
  · intro h S e c
    rw [holds_implies]
    intro U d hc
    rw [holds_inf, equalizerSubobject_factors_iff, equalizerSubobject_factors_iff] at hc
    rw [holds_pull, comp_lift]
    have e₁ : (d ≫ lift c (e ≫ w)) ≫ fst _ _ = d ≫ c := by rw [Category.assoc, lift_fst]
    have e₂ : (d ≫ lift c (e ≫ w)) ≫ snd _ _ = d ≫ e ≫ w := by rw [Category.assoc, lift_snd]
    simp only [← Category.assoc] at hc ⊢
    simp only [← Category.assoc] at e₁ e₂
    rw [e₁, e₂] at hc
    rw [e₁]
    exact h (d ≫ e) _ _ ⟨_, by rw [hc.1]; simp only [Category.assoc], rfl⟩
      ⟨_, by rw [hc.2]; simp only [Category.assoc], rfl⟩

theorem isClosed_valueSub (R : Subobject (D₁ ⊗ D₂)) :
    IsClosed (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂) (valueSub R) := by
  intro T w w' m hr hw
  rw [factors_valueSub] at hw ⊢
  intro S e d₁ d₂ h₁ h₂
  obtain ⟨r₁, r₂⟩ := (prod_res _ _ _).mp hr
  exact hw e d₁ d₂ (h₁.res (r₁.comp e)) (h₂.res (r₂.comp e))

variable (X 𝒩 ρ) in
/-- **The relation `R` between the values**, in the topos of trees. -/
def valueRel (R : Subobject (D₁ ⊗ D₂)) : Subobject (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂) :=
  ofStages _ (isClosed_valueSub R)

theorem at_valueRel (w : T ⟶ (shiftConst ρ X 𝒩 D₁ ⊗ shiftConst ρ X 𝒩 D₂).total) :
    At (valueRel ρ X 𝒩 R) w ↔ (valueSub R).Factors w := at_ofStages _ _ _

theorem related_valueRel {a : T ⟶ (shiftConst ρ X 𝒩 D₁).total}
    {b : T ⟶ (shiftConst ρ X 𝒩 D₂).total} : Related (valueRel ρ X 𝒩 R) a b ↔
      a ≫ (shiftConst ρ X 𝒩 D₁).stage = b ≫ (shiftConst ρ X 𝒩 D₂).stage ∧
      a ≫ (shiftConst ρ X 𝒩 D₁).base = b ≫ (shiftConst ρ X 𝒩 D₂).base ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (d₁ : S ⟶ D₁) (d₂ : S ⟶ D₂), HasVal (e ≫ a) d₁ → HasVal (e ≫ b) d₂ →
        R.Factors (lift d₁ d₂) := by
  constructor
  · intro h
    refine ⟨h.stage, h.base, ?_⟩
    have k := (related_iff_pair h.stage h.base).mp h
    rw [at_valueRel, factors_valueSub, pair_fst, pair_snd] at k
    exact k
  · rintro ⟨hs, hb, h⟩
    rw [related_iff_pair hs hb, at_valueRel, factors_valueSub, pair_fst, pair_snd]
    exact h

/-- At a positive stage the relation is `R` on the values. -/
theorem related_valueRel_succ {a : T ⟶ (shiftConst ρ X 𝒩 D₁).total}
    {b : T ⟶ (shiftConst ρ X 𝒩 D₂).total} {d₁ : T ⟶ D₁} {d₂ : T ⟶ D₂}
    (h₁ : HasVal a d₁) (h₂ : HasVal b d₂)
    (hs : a ≫ (shiftConst ρ X 𝒩 D₁).stage = b ≫ (shiftConst ρ X 𝒩 D₂).stage)
    (hb : a ≫ (shiftConst ρ X 𝒩 D₁).base = b ≫ (shiftConst ρ X 𝒩 D₂).base) :
    Related (valueRel ρ X 𝒩 R) a b ↔ R.Factors (lift d₁ d₂) := by
  rw [related_valueRel]
  constructor
  · intro h
    exact h.2.2 (𝟙 T) d₁ d₂ (by rwa [Category.id_comp]) (by rwa [Category.id_comp])
  · intro h
    refine ⟨hs, hb, fun S e x y hx hy => ?_⟩
    rw [hx.unique (h₁.comp e), hy.unique (h₂.comp e), ← comp_lift]
    exact holds_precomp h e

/-- At stage zero the relation is total. -/
theorem related_valueRel_zero {a : T ⟶ (shiftConst ρ X 𝒩 D₁).total}
    {b : T ⟶ (shiftConst ρ X 𝒩 D₂).total}
    (ha : a ≫ (shiftConst ρ X 𝒩 D₁).stage = 𝒩.zeroAt T)
    (hs : a ≫ (shiftConst ρ X 𝒩 D₁).stage = b ≫ (shiftConst ρ X 𝒩 D₂).stage)
    (hb : a ≫ (shiftConst ρ X 𝒩 D₁).base = b ≫ (shiftConst ρ X 𝒩 D₂).base) :
    Related (valueRel ρ X 𝒩 R) a b :=
  related_valueRel.mpr ⟨hs, hb, fun S e x _ hx _ => (hx.degenerate (by
    rw [Category.assoc, ha, 𝒩.comp_zeroAt])).factors _ _⟩

end Relations

/-! ## The order -/

section Order

variable (P : OmegaCat ρ)

variable (X 𝒩) in
/-- **The poset `▷ΔP`** of the topos of trees: a point at stage zero, and `P` at every positive
stage. -/
def laterConst : OmegaCat (truthRepresentation X 𝒩 ρ) :=
  OmegaCat.ofMatrix (A := shiftConst ρ X 𝒩 P.carrier) (valueRel ρ X 𝒩 P.matrix)
    (fun T f => (factors_lift_iff f f).mpr (related_valueRel.mpr ⟨rfl, rfl,
      fun S e d₁ d₂ h₁ h₂ => by
        rw [h₁.unique h₂]
        exact P.refl _⟩))
    (fun T f g h hfg hgh => (factors_lift_iff f h).mpr (by
      obtain ⟨hs, hb, k⟩ := related_valueRel.mp ((factors_lift_iff f g).mp hfg)
      obtain ⟨hs', hb', k'⟩ := related_valueRel.mp ((factors_lift_iff g h).mp hgh)
      refine related_valueRel.mpr ⟨hs.trans hs', hb.trans hb', fun S e d₁ d₂ h₁ h₂ => ?_⟩
      obtain ⟨n, hn⟩ := h₁.exists_stage
      obtain ⟨d, hd⟩ := exists_hasVal (a := e ≫ g.arrow) (k := n) (by
        rw [← hn, Category.assoc, Category.assoc, hs])
      exact P.trans (k e d₁ d h₁ hd) (k' e d d₂ hd h₂)))

@[simp] theorem laterConst_carrier :
    (laterConst X 𝒩 P).carrier = shiftConst ρ X 𝒩 P.carrier := rfl

theorem laterConst_matrix : (laterConst X 𝒩 P).matrix = valueRel ρ X 𝒩 P.matrix := by
  unfold laterConst
  exact OmegaCat.matrix_ofMatrix _ _ _

variable {P}

/-- **The order of `▷ΔP` is the order of the values.** -/
theorem below_laterConst {a b : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total} :
    Below (laterConst X 𝒩 P) a b ↔ Related (valueRel ρ X 𝒩 P.matrix) a b := by
  change Related (laterConst X 𝒩 P).matrix a b ↔ _
  rw [laterConst_matrix]

/-- `(▷ΔP)₀` is a point. -/
theorem laterConst_zero ⦃T : C⦄ (a b : T ⟶ (laterConst X 𝒩 P).carrier.total)
    (ha : a ≫ (laterConst X 𝒩 P).carrier.stage = 𝒩.zeroAt T)
    (hb : b ≫ (laterConst X 𝒩 P).carrier.stage = 𝒩.zeroAt T)
    (h : a ≫ (laterConst X 𝒩 P).carrier.base = b ≫ (laterConst X 𝒩 P).carrier.base) : a = b := by
  have ea := later_zero ρ (A := const X 𝒩 P.carrier) ha
  have eb := later_zero ρ (A := const X 𝒩 P.carrier) hb
  rw [ea, eb]
  exact congrArg (· ≫ laterZero ρ (const X 𝒩 P.carrier)) h

end Order

/-! ## Ideals, by cases on the stage -/

section Cases

variable [∀ S : C, MonoidalClosed (Over S)]
variable {Q : OmegaCat (truthRepresentation X 𝒩 ρ)} {A Γ : InverseDiagram 𝒩 X}

include ρ in
/-- An element which exists locally at stage zero and at positive stages exists locally. -/
theorem locally_of_cases (R : Subobject (A ⊗ Γ)) (γ : T ⟶ Γ.total)
    (h₀ : ∀ ⦃S : C⦄ (e : S ⟶ T), (e ≫ γ) ≫ Γ.stage = 𝒩.zeroAt S →
      Locally S (fun U d => ∃ a : U ⟶ A.total, Related R a (d ≫ e ≫ γ)))
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N), (e ≫ γ) ≫ Γ.stage = k ≫ 𝒩.succ →
      Locally S (fun U d => ∃ a : U ⟶ A.total, Related R a (d ≫ e ≫ γ))) :
    Locally T (fun S e => ∃ a : S ⟶ A.total, Related R a (e ≫ γ)) := by
  refine (at_existsOn R γ).mp (𝒩.cases_on ρ (γ ≫ Γ.stage) (fun S e he => ?_) fun S e k he => ?_)
  · exact (at_existsOn R (e ≫ γ)).mpr (h₀ e (by rwa [Category.assoc]))
  · exact (at_existsOn R (e ≫ γ)).mpr (h₁ e k (by rwa [Category.assoc]))

/-- **Inhabitedness and directedness may be checked at stage zero and at positive stages.** -/
theorem isIdeal_of_cases (F : Subobject (Q.carrier ⊗ Γ))
    (lower : ∀ ⦃T : C⦄ {a b : T ⟶ Q.carrier.total} {γ : T ⟶ Γ.total},
      Below Q a b → Related F b γ → Related F a γ)
    (i₀ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ.total), γ ≫ Γ.stage = 𝒩.zeroAt T →
      Locally T (fun S e => ∃ a : S ⟶ Q.carrier.total, Related F a (e ≫ γ)))
    (i₁ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ.total) (k : T ⟶ 𝒩.N), γ ≫ Γ.stage = k ≫ 𝒩.succ →
      Locally T (fun S e => ∃ a : S ⟶ Q.carrier.total, Related F a (e ≫ γ)))
    (d₀ : ∀ ⦃T : C⦄ {a b : T ⟶ Q.carrier.total} {γ : T ⟶ Γ.total}, γ ≫ Γ.stage = 𝒩.zeroAt T →
      Related F a γ → Related F b γ → Locally T (fun S e => ∃ c : S ⟶ Q.carrier.total,
        Related F c (e ≫ γ) ∧ Below Q (e ≫ a) c ∧ Below Q (e ≫ b) c))
    (d₁ : ∀ ⦃T : C⦄ {a b : T ⟶ Q.carrier.total} {γ : T ⟶ Γ.total} (k : T ⟶ 𝒩.N),
      γ ≫ Γ.stage = k ≫ 𝒩.succ →
      Related F a γ → Related F b γ → Locally T (fun S e => ∃ c : S ⟶ Q.carrier.total,
        Related F c (e ≫ γ) ∧ Below Q (e ≫ a) c ∧ Below Q (e ≫ b) c)) :
    Ideal.IsIdeal Q F := by
  refine (isIdeal_iff F).mpr ⟨lower, fun T γ => ?_, fun T a b γ ha hb => ?_⟩
  · exact locally_of_cases (ρ := ρ) F γ (fun S e => i₀ (e ≫ γ)) (fun S e => i₁ (e ≫ γ))
  · let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift Q.carrier.stage Q.carrier.base
    let a' := asFamily (A := Q.carrier) a w rfl
    let b' := asFamily (A := Q.carrier) b w
      (family_eq (ha.stage.trans hb.stage.symm) (ha.base.trans hb.base.symm))
    let γ' := asFamily (A := Γ) γ w (family_eq ha.stage ha.base)
    have hs : freeUnit (Over.mk w) ≫ (free (Over.mk w)).stage = γ ≫ Γ.stage := by
      have h : (freeUnit (Over.mk w) ≫ (extension γ').arrow) ≫ Γ.stage = γ ≫ Γ.stage :=
        congrArg (· ≫ Γ.stage) (extension_unit γ')
      rwa [stage_comp] at h
    have key : ∀ ⦃S : C⦄ (e : S ⟶ T) (z : S ⟶ Q.carrier.total),
        Related (boundRel Q F (extension a') (extension b') (extension γ')) z
          (e ≫ freeUnit (Over.mk w)) ↔
        Related F z (e ≫ γ) ∧ Below Q (e ≫ a) z ∧ Below Q (e ≫ b) z := fun S e z => by
      rw [related_boundRel, Category.assoc, Category.assoc, Category.assoc, extension_unit,
        extension_unit, extension_unit]
      exact Iff.rfl
    refine (locally_of_cases (ρ := ρ) (boundRel Q F (extension a') (extension b') (extension γ'))
      (freeUnit (Over.mk w)) (fun S e he => ?_) (fun S e k he => ?_)).map
        fun S e ⟨z, hz⟩ => ⟨z, (key e z).mp hz⟩
    · rw [Category.assoc, hs, ← Category.assoc] at he
      refine (d₀ he (ha.comp e) (hb.comp e)).map fun U d ⟨z, hz⟩ => ⟨z, ?_⟩
      rw [← Category.assoc]
      refine (key (d ≫ e) z).mpr ?_
      simpa only [Category.assoc] using hz
    · rw [Category.assoc, hs, ← Category.assoc] at he
      refine (d₁ k he (ha.comp e) (hb.comp e)).map fun U d ⟨z, hz⟩ => ⟨z, ?_⟩
      rw [← Category.assoc]
      refine (key (d ≫ e) z).mpr ?_
      simpa only [Category.assoc] using hz

end Cases

/-! ## The ideals of `▷ΔP` given by ideals of `P` -/

section Ideals

variable [∀ S : C, MonoidalClosed (Over S)] (P : OmegaCat ρ)

/-- Membership of the value in an ideal of `P` is an ideal of `▷ΔP`. -/
theorem isIdeal_valueRel : Ideal.IsIdeal (laterConst X 𝒩 P)
    (valueRel ρ X 𝒩 (Ideal.family P) :
      Subobject ((laterConst X 𝒩 P).carrier ⊗ shiftConst ρ X 𝒩 (Ideal.obj P).carrier)) := by
  refine isIdeal_of_cases _ ?_ ?_ ?_ ?_ ?_
  · intro T a b γ hab hb
    obtain ⟨hs, hx, k⟩ := related_valueRel.mp (below_laterConst.mp hab)
    obtain ⟨hs', hx', k'⟩ := related_valueRel.mp hb
    refine related_valueRel.mpr ⟨hs.trans hs', hx.trans hx', fun S e q I hq hI => ?_⟩
    obtain ⟨n, hn⟩ := hq.exists_stage
    obtain ⟨q', hq'⟩ := exists_hasVal (a := e ≫ b) (k := n) (by
      rw [← hn, Category.assoc, Category.assoc]
      exact congrArg (e ≫ ·) hs.symm)
    exact Ideal.lower P (k e q q' hq hq') (k' e q' I hq' hI)
  · intro T γ h
    refine Locally.here ⟨(γ ≫ (shiftConst ρ X 𝒩 (Ideal.obj P).carrier).base) ≫
      laterZero ρ (const X 𝒩 P.carrier), ?_⟩
    rw [Category.id_comp]
    exact related_valueRel_zero (laterZero_stage ρ _) ((laterZero_stage ρ _).trans h.symm)
      (laterZero_base ρ _)
  · intro T γ k h
    obtain ⟨I, hI⟩ := exists_hasVal h
    refine (Ideal.inhabited P I).map fun S e ⟨q, hq⟩ =>
      ⟨succElement ρ (e ≫ k) (e ≫ γ ≫ (shiftConst ρ X 𝒩 (Ideal.obj P).carrier).base) q, ?_⟩
    refine (related_valueRel_succ (hasVal_succElement _ _ _) (hI.comp e) ?_ ?_).mpr hq
    · rw [succElement_stage, Category.assoc, Category.assoc, h]
    · rw [succElement_base, Category.assoc]
  · intro T a b γ h ha hb
    have e : b = a := laterConst_zero (P := P) b a (hb.stage.trans h) (ha.stage.trans h)
      (hb.base.trans ha.base.symm)
    refine Locally.here ⟨a, ?_, ?_, ?_⟩
    · rwa [Category.id_comp]
    · rw [Category.id_comp]
      exact below_refl _ a
    · rw [Category.id_comp, e]
      exact below_refl _ a
  · intro T a b γ k h ha hb
    obtain ⟨I, hI⟩ := exists_hasVal h
    obtain ⟨q, hq⟩ := exists_hasVal (a := a) (ha.stage.trans h)
    obtain ⟨r, hr⟩ := exists_hasVal (a := b) (hb.stage.trans h)
    have hqI := (related_valueRel_succ hq hI ha.stage ha.base).mp ha
    have hrI := (related_valueRel_succ hr hI hb.stage hb.base).mp hb
    refine (Ideal.directed P hqI hrI).map fun S e ⟨z, hz, h₁, h₂⟩ =>
      ⟨succElement ρ (e ≫ k) (e ≫ γ ≫ (shiftConst ρ X 𝒩 (Ideal.obj P).carrier).base) z, ?_, ?_, ?_⟩
    · refine (related_valueRel_succ (hasVal_succElement _ _ _) (hI.comp e) ?_ ?_).mpr hz
      · rw [succElement_stage, Category.assoc, Category.assoc, h]
      · rw [succElement_base, Category.assoc]
    · refine below_laterConst.mpr ((related_valueRel_succ (hq.comp e) (hasVal_succElement _ _ _)
        ?_ ?_).mpr h₁)
      · rw [succElement_stage, Category.assoc, Category.assoc, ← h]
        exact congrArg (e ≫ ·) ha.stage
      · rw [succElement_base, Category.assoc]
        exact congrArg (e ≫ ·) ha.base
    · refine below_laterConst.mpr ((related_valueRel_succ (hr.comp e) (hasVal_succElement _ _ _)
        ?_ ?_).mpr h₂)
      · rw [succElement_stage, Category.assoc, Category.assoc, ← h]
        exact congrArg (e ≫ ·) hb.stage
      · rw [succElement_base, Category.assoc]
        exact congrArg (e ≫ ·) hb.base

variable [MonoidalClosed (InverseDiagram 𝒩 X)]

variable (X 𝒩) in
/-- **The ideals of `▷ΔP` given by the ideals of `P`**: everything at stage zero, and the given
ideal at every positive stage. -/
def shiftIdeals : shiftConst ρ X 𝒩 (Ideal.obj P).carrier ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier :=
  Ideal.encode (laterConst X 𝒩 P) (valueRel ρ X 𝒩 (Ideal.family P)) (isIdeal_valueRel P)

variable {P}

theorem memAt_shiftIdeals (a : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total)
    (γ : T ⟶ (shiftConst ρ X 𝒩 (Ideal.obj P).carrier).total) :
    MemAt (shiftIdeals X 𝒩 P) a γ ↔ Related (valueRel ρ X 𝒩 (Ideal.family P)) a γ :=
  iff_of_eq (congrArg (fun F => Related F a γ) (changeParam_encode _ (isIdeal_valueRel P)))

/-- **Principal ideals go to principal ideals.** -/
theorem yoneda_shiftIdeals : laterMap ρ (constMap X 𝒩 (Ideal.yoneda P).arrow) ≫
    shiftIdeals X 𝒩 P = (Ideal.yoneda (laterConst X 𝒩 P)).arrow := by
  refine ideal_hom_ext fun T a γ => ?_
  have h := memAt_yoneda (P := laterConst X 𝒩 P) (𝟙 _) a γ
  rw [Category.id_comp, id_arrow, Category.comp_id] at h
  rw [memAt_comp, memAt_shiftIdeals, h, below_laterConst, related_valueRel, related_valueRel,
    stage_comp, base_comp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro k S e q r hq hr
    have := k e q (r ≫ (Ideal.yoneda P).arrow) hq (by
      rw [← Category.assoc]
      exact hr.map _)
    exact (Ideal.mem_yoneda P q r).mp this
  · intro k S e q I hq hI
    rw [← Category.assoc] at hI
    obtain ⟨r, hr, rfl⟩ := (hasVal_map_iff _ _).mp hI
    exact (Ideal.mem_yoneda P q r).mpr (k e q r hq hr)

end Ideals

/-! ## The ideals at stage one -/

section StageOne

variable [∀ S : C, MonoidalClosed (Over S)] [MonoidalClosed (InverseDiagram 𝒩 X)]
variable {Q : OmegaCat (truthRepresentation X 𝒩 ρ)}

/-- Elements of the diagram of ideals agree when their restrictions have the same members. -/
theorem idealElement_ext {I K : T ⟶ (Ideal.obj Q).carrier.total}
    (hs : I ≫ (Ideal.obj Q).carrier.stage = K ≫ (Ideal.obj Q).carrier.stage)
    (hb : I ≫ (Ideal.obj Q).carrier.base = K ≫ (Ideal.obj Q).carrier.base)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (m : S ⟶ 𝒩.N) (I' K' : S ⟶ (Ideal.obj Q).carrier.total),
      (Ideal.obj Q).carrier.Res (e ≫ I) m I' → (Ideal.obj Q).carrier.Res (e ≫ K) m K' →
        ∀ a : S ⟶ Q.carrier.total, MemAt (𝟙 (Ideal.obj Q).carrier) a I' ↔
          MemAt (𝟙 (Ideal.obj Q).carrier) a K') : I = K := by
  let w : T ⟶ 𝒩.N ⊗ X := I ≫ lift (Ideal.obj Q).carrier.stage (Ideal.obj Q).carrier.base
  let I₁ := asFamily (A := (Ideal.obj Q).carrier) I w rfl
  let K₁ := asFamily (A := (Ideal.obj Q).carrier) K w (family_eq hs hb)
  have e : extension I₁ = extension K₁ := ideal_hom_ext fun S a γ => by
    have hr := free_res_unit (Over.mk w) γ
    have hI := (extension I₁).natural hr
    have hK := (extension K₁).natural hr
    rw [Category.assoc, extension_unit] at hI hK
    have k := h _ _ _ _ hI hK a
    rw [← memAt_comp, ← memAt_comp, Category.comp_id, Category.comp_id] at k
    exact k
  have h₁ := extension_unit I₁
  have h₂ := extension_unit K₁
  rw [e, h₂] at h₁
  exact h₁.symm

variable (𝒩) in
/-- The stage one. -/
def oneAt (T : C) : T ⟶ 𝒩.N := 𝒩.zeroAt T ≫ 𝒩.succ

variable (𝒩) in
theorem comp_oneAt (e : S ⟶ T) : e ≫ oneAt 𝒩 T = oneAt 𝒩 S := by
  rw [oneAt, oneAt, ← Category.assoc, 𝒩.comp_zeroAt]

variable (P : OmegaCat ρ)

variable (𝒩) in
/-- The ideal of `▷ΔP` at stage one over `x` given by an ideal `K` of `P`. -/
def stageOne (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) :
    T ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total :=
  succElement ρ (𝒩.zeroAt T) x K ≫ (shiftIdeals X 𝒩 P).arrow

variable {P}

theorem stageOne_stage (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) :
    stageOne 𝒩 P x K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T := by
  rw [stageOne, stage_comp, succElement_stage, oneAt]

theorem stageOne_base (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) :
    stageOne 𝒩 P x K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base = x := by
  rw [stageOne, base_comp, succElement_base]

theorem comp_stageOne (e : S ⟶ T) (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) :
    e ≫ stageOne 𝒩 P x K = stageOne 𝒩 P (e ≫ x) (e ≫ K) := by
  rw [stageOne, stageOne, ← Category.assoc, comp_succElement, 𝒩.comp_zeroAt]

/-- **The members at stage one are the members of the given ideal.** -/
theorem memAt_stageOne (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) (q : T ⟶ P.carrier) :
    MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) (succElement ρ (𝒩.zeroAt T) x q)
      (stageOne 𝒩 P x K) ↔ Ideal.Mem P q K := by
  rw [stageOne, ← memAt_comp, Category.comp_id, memAt_shiftIdeals]
  refine related_valueRel_succ (hasVal_succElement _ _ _) (hasVal_succElement _ _ _) ?_ ?_
  · rw [succElement_stage, succElement_stage]
  · rw [succElement_base, succElement_base]

/-- An ideal contains the point of `(▷ΔP)₀`. -/
theorem memAt_zero (I : T ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total)
    (a : T ⟶ (shiftConst ρ X 𝒩 P.carrier).total)
    (h₀ : I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = 𝒩.zeroAt T)
    (hs : a ≫ (shiftConst ρ X 𝒩 P.carrier).stage =
      I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage)
    (hb : a ≫ (shiftConst ρ X 𝒩 P.carrier).base =
      I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base) :
    MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a I := by
  obtain ⟨S, e, he, b, hbI⟩ :=
    (memAt_isStageIdeal (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier)).inhabited I
  refine related_of_cover e ?_
  have hz : (e ≫ I) ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = 𝒩.zeroAt S := by
    rw [Category.assoc, h₀, 𝒩.comp_zeroAt]
  have e' : e ≫ a = b := laterConst_zero (P := P) _ _
    (by
      rw [Category.assoc]
      exact (congrArg (e ≫ ·) (hs.trans h₀)).trans (𝒩.comp_zeroAt e))
    (hbI.stage.trans hz)
    (by
      rw [Category.assoc]
      refine (congrArg (e ≫ ·) hb).trans ?_
      rw [← Category.assoc]
      exact hbI.base.symm)
  rw [e']
  exact hbI

/-- Two ideals at stage one with the same members agree. -/
theorem stageOne_ext {I K : T ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total}
    (hI : I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T)
    (hK : K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T)
    (hb : I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base =
      K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
      MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a (e ≫ I) ↔
        MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a (e ≫ K)) : I = K := by
  -- one inclusion between the restrictions to a stage `m ≤ 1`, by cases on `m`
  have key : ∀ {I K : T ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total},
      I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T →
      K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T →
      I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base =
        K ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base →
      (∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (shiftConst ρ X 𝒩 P.carrier).total),
        MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a (e ≫ I) →
          MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a (e ≫ K)) →
      ∀ ⦃S : C⦄ (e : S ⟶ T) (m : S ⟶ 𝒩.N)
        (I' K' : S ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total),
        (Ideal.obj (laterConst X 𝒩 P)).carrier.Res (e ≫ I) m I' →
        (Ideal.obj (laterConst X 𝒩 P)).carrier.Res (e ≫ K) m K' →
        ∀ a : S ⟶ (laterConst X 𝒩 P).carrier.total,
          MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a I' →
            MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a K' := by
    intro I K hI hK hb h S e m I' K' hI' hK' a ha
    have hs : a ≫ (laterConst X 𝒩 P).carrier.stage =
        K' ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage :=
      ha.stage.trans (hI'.stage.trans hK'.stage.symm)
    have hx : a ≫ (laterConst X 𝒩 P).carrier.base =
        K' ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base := by
      refine ha.base.trans (hI'.base.trans (Eq.trans ?_ hK'.base.symm))
      rw [Category.assoc, Category.assoc, hb]
    refine (related_iff_pair hs hx).mpr (𝒩.cases_on ρ m (fun U d hd => ?_) fun U d k hd => ?_)
    · refine (related_iff_at _).mp ?_
      rw [Category.assoc, Category.assoc, pair_fst, pair_snd]
      have hK₀ : (d ≫ K') ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = 𝒩.zeroAt U := by
        rw [Category.assoc, hK'.stage, hd]
      refine memAt_zero (d ≫ K') (d ≫ a) hK₀ ?_ ?_
      · rw [Category.assoc, Category.assoc]
        exact congrArg (d ≫ ·) hs
      · rw [Category.assoc, Category.assoc]
        exact congrArg (d ≫ ·) hx
    · refine (related_iff_at _).mp ?_
      rw [Category.assoc, Category.assoc, pair_fst, pair_snd]
      have hm : d ≫ m = oneAt 𝒩 U := by
        have hle := 𝒩.le_precomp hI'.le d
        rw [Category.assoc, hI, comp_oneAt, comp_oneAt, hd, oneAt, 𝒩.succ_le_succ_iff] at hle
        rw [hd, 𝒩.eq_zero_of_le_zero ρ hle, oneAt]
      have hI₁ := hI'.comp d
      have hK₁ := hK'.comp d
      rw [hm] at hI₁ hK₁
      have eI := hI₁.eq_self (by
        rw [Category.assoc, Category.assoc, hI, comp_oneAt, comp_oneAt])
      have eK := hK₁.eq_self (by
        rw [Category.assoc, Category.assoc, hK, comp_oneAt, comp_oneAt])
      have h' := ha.comp d
      rw [eI, ← Category.assoc] at h'
      rw [eK, ← Category.assoc]
      exact h (d ≫ e) (d ≫ a) h'
  exact idealElement_ext (hI.trans hK.symm) hb fun S e m I' K' hI' hK' a =>
    ⟨key hI hK hb (fun S e a => (h e a).mp) e m I' K' hI' hK' a,
      key hK hI hb.symm (fun S e a => (h e a).mpr) e m K' I' hK' hI' a⟩

/-- **At stage one the ideals of `▷ΔP` in the topos of trees are the ideals of `P`.** -/
theorem existsUnique_stageOne (I : T ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier.total)
    (hI : I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.stage = oneAt 𝒩 T) :
    ∃! K : T ⟶ (Ideal.obj P).carrier,
      I = stageOne 𝒩 P (I ≫ (Ideal.obj (laterConst X 𝒩 P)).carrier.base) K := by
  let B := (Ideal.obj (laterConst X 𝒩 P)).carrier
  let x : T ⟶ X := I ≫ B.base
  let F₀ := Family.changeParam (Ideal.family (laterConst X 𝒩 P)) (𝟙 B)
  -- the generic element of `P` in context `T`, and the ideal in that context
  let q₀ : P.carrier ⊗ T ⟶ (laterConst X 𝒩 P).carrier.total :=
    succElement ρ (𝒩.zeroAt _) (snd P.carrier T ≫ x) (fst P.carrier T)
  let I₀ : P.carrier ⊗ T ⟶ B.total := snd P.carrier T ≫ I
  have hs : q₀ ≫ (laterConst X 𝒩 P).carrier.stage = I₀ ≫ B.stage := by
    refine (succElement_stage _ _ _).trans ?_
    have k : I₀ ≫ B.stage = oneAt 𝒩 _ := (Category.assoc _ _ _).trans
      ((congrArg (snd P.carrier T ≫ ·) hI).trans (comp_oneAt 𝒩 _))
    exact k.symm
  have hx : q₀ ≫ (laterConst X 𝒩 P).carrier.base = I₀ ≫ B.base := by
    refine (succElement_base _ _ _).trans ?_
    rw [Category.assoc]
  let F : Subobject (P.carrier ⊗ T) := pull (pair q₀ I₀ hs hx) (stages F₀)
  have hF : ∀ ⦃S : C⦄ (q : S ⟶ P.carrier) (e : S ⟶ T), Family.Holds F q e ↔
      MemAt (𝟙 B) (succElement ρ (𝒩.zeroAt S) (e ≫ x) q) (e ≫ I) := fun S q e => by
    refine (holds_pull _ _ _).trans ?_
    have k := related_iff_at (F := F₀) (lift q e ≫ pair q₀ I₀ hs hx)
    refine k.symm.trans ?_
    rw [Category.assoc, Category.assoc, pair_fst, pair_snd]
    have e₁ : lift q e ≫ q₀ = succElement ρ (𝒩.zeroAt S) (e ≫ x) q := by
      refine (comp_succElement _ _ _ _).trans ?_
      rw [𝒩.comp_zeroAt, lift_fst, lift_snd_assoc]
    have e₂ : lift q e ≫ I₀ = e ≫ I := lift_snd_assoc _ _ _
    rw [e₁, e₂]
  have hst : ∀ ⦃S : C⦄ (e : S ⟶ T), (e ≫ I) ≫ B.stage = 𝒩.zeroAt S ≫ 𝒩.succ := fun S e => by
    rw [Category.assoc, hI, comp_oneAt, oneAt]
  have ideal₀ := memAt_isStageIdeal (𝟙 B)
  have hle : ∀ ⦃S : C⦄ (e : S ⟶ T) (q r : S ⟶ P.carrier),
      Below (laterConst X 𝒩 P) (succElement ρ (𝒩.zeroAt S) (e ≫ x) q)
        (succElement ρ (𝒩.zeroAt S) (e ≫ x) r) ↔ P.relates q r := fun S e q r =>
    below_laterConst.trans (related_valueRel_succ (hasVal_succElement _ _ _)
      (hasVal_succElement _ _ _) (by rw [succElement_stage, succElement_stage])
      (by rw [succElement_base, succElement_base]))
  -- a member at stage one is given by its value
  have hval : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ (laterConst X 𝒩 P).carrier.total),
      a ≫ (laterConst X 𝒩 P).carrier.stage = (e ≫ I) ≫ B.stage →
      a ≫ (laterConst X 𝒩 P).carrier.base = (e ≫ I) ≫ B.base →
        ∃ q, a = succElement ρ (𝒩.zeroAt S) (e ≫ x) q := fun S e a h₁ h₂ => by
    obtain ⟨q, hq⟩ := exists_hasVal (a := a) (h₁.trans (hst e))
    refine ⟨q, (hq.eq_succElement (h₁.trans (hst e))).trans ?_⟩
    rw [show a ≫ (shiftConst ρ X 𝒩 P.carrier).base = e ≫ x from h₂.trans (Category.assoc _ _ _)]
  have hideal : Ideal.IsIdeal P F := by
    refine ⟨fun {S} j a b hab hb => ?_, fun {S} j => ?_, fun {S} j a b ha hb => ?_⟩
    · exact (hF a j).mpr (ideal₀.lower ((hle j a b).mpr hab) ((hF b j).mp hb))
    · refine (ideal₀.inhabited (j ≫ I)).map fun U d ⟨a, ha⟩ => ?_
      rw [← Category.assoc] at ha
      obtain ⟨q, rfl⟩ := hval (d ≫ j) a ha.stage ha.base
      exact ⟨q, (hF q (d ≫ j)).mpr ha⟩
    · refine (ideal₀.directed ((hF a j).mp ha) ((hF b j).mp hb)).map
        fun U d ⟨c, hc, h₁, h₂⟩ => ?_
      rw [← Category.assoc] at hc
      obtain ⟨q, rfl⟩ := hval (d ≫ j) c hc.stage hc.base
      rw [comp_succElement, 𝒩.comp_zeroAt, ← Category.assoc] at h₁ h₂
      exact ⟨q, (hF q (d ≫ j)).mpr hc, (hle _ _ _).mp h₁, (hle _ _ _).mp h₂⟩
  let K := Ideal.encode P F hideal
  have hK : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ P.carrier), Ideal.Mem P q (e ≫ K) ↔
      MemAt (𝟙 B) (succElement ρ (𝒩.zeroAt S) (e ≫ x) q) (e ≫ I) := fun S e q =>
    (Ideal.mem_encode P F hideal q e).trans (hF q e)
  refine ⟨K, ?_, fun K' h' => ?_⟩
  · refine stageOne_ext hI (stageOne_stage _ _) (stageOne_base _ _).symm fun S e a => ?_
    rw [comp_stageOne]
    constructor
    · intro ha
      obtain ⟨q, rfl⟩ := hval e a ha.stage ha.base
      exact (memAt_stageOne _ _ _).mpr ((hK e q).mpr ha)
    · intro ha
      obtain ⟨q, rfl⟩ := hval e a
        (ha.stage.trans ((stageOne_stage _ _).trans (hst e).symm))
        (ha.base.trans ((stageOne_base _ _).trans (Category.assoc _ _ _).symm))
      exact (hK e q).mp ((memAt_stageOne _ _ _).mp ha)
  · refine Ideal.ext P fun S e q => ?_
    rw [hK]
    have h₁ : e ≫ I = stageOne 𝒩 P (e ≫ x) (e ≫ K') := by
      rw [← comp_stageOne, ← h']
    rw [h₁]
    exact (memAt_stageOne _ _ _).symm

end StageOne

end InverseDiagram

end EffectiveDomainTheory
