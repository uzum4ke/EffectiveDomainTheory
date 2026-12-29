import EffectiveDomainTheory.PartialFunctions.Guarded.InverseLimits

/-!
# The later functor and its pointing (§34.6)

The later diagram `▷A` has `(▷A)₀ = X` and `(▷A)ₙ₊₁ = Aₙ` (for `X = 1` this is `(▷A)₀ = 1`). Its
total object is `X + A`, where `x` has stage zero over `x` and `a` has the stage `stage a + 1` over
the base point of `a`. Restrictions are

  `w|₀ = base w`,   `a|ₖ₊₁ = a|ₖ` in `A`

(`InverseDiagram.later_res_zero`, `InverseDiagram.later_res_inr`). Its elements at stage zero are
the points of `X` (`InverseDiagram.later_zero`), and its elements at stage `n + 1` are the elements
of `A` at stage `n` (`InverseDiagram.later_succ`).

The pointing `next : A → ▷A` sends `a`, at stage `n`, to the restriction to stage `n` of the element
`a` of `▷A` at stage `n + 1` (`InverseDiagram.next_res`). So `next₀` is the base point
(`InverseDiagram.next_zero`) and `nextₙ₊₁` is the adjacent restriction `Aₙ₊₁ → Aₙ`
(`InverseDiagram.next_succ`). Both `▷` and `next` are natural (`InverseDiagram.laterFunctor`,
`InverseDiagram.nextNat`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω) [HasFiniteCoproducts C]
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## The object `X + A` over `N × X` -/

section Object

variable (A : InverseDiagram 𝒩 X)

/-- The stage in `▷A`: zero on `X` and the successor of the stage on `A`. -/
def laterStage : X ⨿ A.total ⟶ 𝒩.N := coprod.desc (𝒩.zeroAt X) (A.stage ≫ 𝒩.succ)

/-- The base point in `▷A`. -/
def laterBase : X ⨿ A.total ⟶ X := coprod.desc (𝟙 X) A.base

variable {A}

theorem inl_laterStage (x : T ⟶ X) : (x ≫ coprod.inl) ≫ laterStage A = 𝒩.zeroAt T := by
  rw [Category.assoc, laterStage, coprod.inl_desc, 𝒩.comp_zeroAt]

theorem inr_laterStage (a : T ⟶ A.total) :
    (a ≫ coprod.inr) ≫ laterStage A = (a ≫ A.stage) ≫ 𝒩.succ := by
  rw [Category.assoc, laterStage, coprod.inr_desc, Category.assoc]

theorem inl_laterBase (x : T ⟶ X) : (x ≫ coprod.inl) ≫ laterBase A = x := by
  rw [Category.assoc, laterBase, coprod.inl_desc, Category.comp_id]

theorem inr_laterBase (a : T ⟶ A.total) : (a ≫ coprod.inr) ≫ laterBase A = a ≫ A.base := by
  rw [Category.assoc, laterBase, coprod.inr_desc]

include ρ in
/-- The elements of `▷A` at stage zero are the points of `X`. -/
theorem eq_inl_of_laterStage {w : T ⟶ X ⨿ A.total} (h : w ≫ laterStage A = 𝒩.zeroAt T) :
    w = (w ≫ laterBase A) ≫ coprod.inl := by
  refine (FiniteSums.coprod_isDisjointUnion ρ X A.total).hom_ext_cases w
    (fun S e x hx => ?_) (fun S e a ha => ?_)
  · rw [← Category.assoc, ← Category.assoc, hx, inl_laterBase]
  · refine FiniteSums.eq_of_degenerate (𝒩.degenerate_of_zero_eq_succ ρ (n := a ≫ A.stage) ?_) _ _
    rw [← inr_laterStage, ← ha, Category.assoc, h, 𝒩.comp_zeroAt]

include ρ in
/-- The elements of `▷A` at stage `n + 1` are the elements of `A` at stage `n`. -/
theorem exists_inr_of_laterStage {w : T ⟶ X ⨿ A.total} {k : T ⟶ 𝒩.N}
    (h : w ≫ laterStage A = k ≫ 𝒩.succ) :
    ∃ a : T ⟶ A.total, w = a ≫ coprod.inr ∧ a ≫ A.stage = k := by
  have U := FiniteSums.coprod_isDisjointUnion ρ X A.total
  have := U.mono_right
  have hw : (Subobject.mk (coprod.inr : A.total ⟶ X ⨿ A.total)).Factors w := by
    refine U.cases w (fun S e x hx => ?_) (fun S e a ha => ?_)
    · have hd : Truth.Degenerate ρ S := 𝒩.degenerate_of_zero_eq_succ ρ (n := e ≫ k) (by
        rw [Category.assoc, ← h, ← Category.assoc, hx, inl_laterStage])
      obtain ⟨a⟩ := FiniteSums.exists_hom_of_degenerate hd A.total
      rw [Subobject.mk_factors_iff]
      exact ⟨a, FiniteSums.eq_of_degenerate hd _ _⟩
    · rw [Subobject.mk_factors_iff]
      exact ⟨a, ha.symm⟩
  obtain ⟨a, rfl⟩ := (Subobject.mk_factors_iff _ _).mp hw
  refine ⟨a, rfl, (cancel_mono 𝒩.succ).mp ?_⟩
  rw [← h]
  exact (inr_laterStage a).symm

/-- Restriction in `▷A`: to the base point at stage zero, and in `A` at positive stages. -/
def LaterRes (A : InverseDiagram 𝒩 X) ⦃T : C⦄ (w : T ⟶ X ⨿ A.total) (m : T ⟶ 𝒩.N)
    (w' : T ⟶ X ⨿ A.total) : Prop :=
  𝒩.le.Factors (lift m (w ≫ laterStage A)) ∧
    (∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ m = 𝒩.zeroAt S →
      e ≫ w' = ((e ≫ w) ≫ laterBase A) ≫ coprod.inl) ∧
    ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N) (a : S ⟶ A.total), e ≫ m = k ≫ 𝒩.succ →
      e ≫ w = a ≫ coprod.inr → ∃ b, A.Res a k b ∧ e ≫ w' = b ≫ coprod.inr

include ρ in
/-- At a positive stage, the restricted element lies in `A`. -/
theorem laterRes_inr {w : T ⟶ X ⨿ A.total} {m : T ⟶ 𝒩.N}
    (hle : 𝒩.le.Factors (lift m (w ≫ laterStage A))) (e : S ⟶ T) {k : S ⟶ 𝒩.N}
    (hk : e ≫ m = k ≫ 𝒩.succ) : ∃ a : S ⟶ A.total, e ≫ w = a ≫ coprod.inr ∧
      𝒩.le.Factors (lift k (a ≫ A.stage)) := by
  have h := 𝒩.le_precomp hle e
  rw [hk] at h
  obtain ⟨j, hj, hkj⟩ := 𝒩.exists_pred_of_succ_le h
  rw [← Category.assoc] at hj
  obtain ⟨a, ha, rfl⟩ := exists_inr_of_laterStage ρ hj
  exact ⟨a, ha, hkj⟩

include ρ in
theorem isRestriction_later (A : InverseDiagram 𝒩 X) :
    IsRestriction (X ⨿ A.total) (laterStage A) (laterBase A) (LaterRes A) where
  comp S T e w w' m h := by
    refine ⟨?_, fun S' d hd => ?_, fun S' d k a hd ha => ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h.1 e
    · rw [← Category.assoc] at hd
      rw [← Category.assoc, ← Category.assoc, h.2.1 (d ≫ e) hd]
    · rw [← Category.assoc] at hd ha
      rw [← Category.assoc]
      exact h.2.2 (d ≫ e) k a hd ha
  ex T w m h := by
    obtain ⟨w', h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases (D := X ⨿ A.total) m
      (P₁ := fun S e b => b = ((e ≫ w) ≫ laterBase A) ≫ coprod.inl)
      (P₂ := fun S e b => ∀ ⦃S' : C⦄ (d : S' ⟶ S) (k : S' ⟶ 𝒩.N) (a : S' ⟶ A.total),
        (d ≫ e) ≫ m = k ≫ 𝒩.succ → (d ≫ e) ≫ w = a ≫ coprod.inr →
          ∃ b', A.Res a k b' ∧ d ≫ b = b' ≫ coprod.inr)
      (fun S S' e d b hb => by rw [hb]; simp only [Category.assoc])
      (fun S S' e d b hb S'' d' k a hk ha => by
        rw [← Category.assoc] at hk ha ⊢
        exact hb (d' ≫ d) k a hk ha)
      (fun S e x hx => ⟨_, rfl⟩)
      (fun S e k hk => by
        obtain ⟨a, ha, hle⟩ := laterRes_inr ρ h e hk
        obtain ⟨b, hb⟩ := exists_res hle
        refine ⟨b ≫ coprod.inr, fun S' d k' a' hk' ha' => ⟨d ≫ b, ?_, by rw [Category.assoc]⟩⟩
        have := (FiniteSums.coprod_isDisjointUnion ρ X A.total).mono_right
        have e₁ : d ≫ k = k' := (cancel_mono 𝒩.succ).mp (by
          rw [← hk', Category.assoc, Category.assoc, hk])
        have e₂ : d ≫ a = a' := (cancel_mono (coprod.inr : A.total ⟶ X ⨿ A.total)).mp (by
          rw [← ha', Category.assoc, Category.assoc, ha])
        rw [← e₁, ← e₂]
        exact hb.comp d)
    refine ⟨w', h, fun S e he => h₁ e (toUnit S) he, fun S e k a hk ha => ?_⟩
    obtain ⟨b, hb, hb'⟩ := h₂ e k hk (𝟙 S) k a (by rwa [Category.id_comp])
      (by rwa [Category.id_comp])
    exact ⟨b, hb, by rwa [Category.id_comp] at hb'⟩
  unique T w b c m h h' := by
    refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [h.2.1 e he, h'.2.1 e he]
    · obtain ⟨a, ha, -⟩ := laterRes_inr ρ h.1 e hk
      obtain ⟨b₁, hb₁, e₁⟩ := h.2.2 e k a hk ha
      obtain ⟨b₂, hb₂, e₂⟩ := h'.2.2 e k a hk ha
      rw [e₁, e₂, hb₁.unique hb₂]
  le T w w' m h := h.1
  stage T w w' m h := by
    refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, h.2.1 e he, inl_laterStage, he]
    · obtain ⟨a, ha, -⟩ := laterRes_inr ρ h.1 e hk
      obtain ⟨b, hb, e₁⟩ := h.2.2 e k a hk ha
      rw [← Category.assoc, e₁, inr_laterStage, hb.stage, hk]
  base T w w' m h := by
    refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, h.2.1 e he, inl_laterBase, Category.assoc]
    · obtain ⟨a, ha, -⟩ := laterRes_inr ρ h.1 e hk
      obtain ⟨b, hb, e₁⟩ := h.2.2 e k a hk ha
      rw [← Category.assoc, e₁, inr_laterBase, hb.base, ← Category.assoc, ha, inr_laterBase]
  refl T w := by
    refine ⟨𝒩.le_refl _, fun S e he => ?_, fun S e k a hk ha => ⟨a, ?_, ha⟩⟩
    · rw [← Category.assoc] at he
      exact eq_inl_of_laterStage ρ he
    · have e₁ : a ≫ A.stage = k := (cancel_mono 𝒩.succ).mp (by
        rw [← hk, ← Category.assoc, ha, inr_laterStage])
      rw [← e₁]
      exact Res.refl a
  trans T w w' w'' m k h h' := by
    have hm : w' ≫ laterStage A = m := by
      refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
      · rw [← Category.assoc, h.2.1 e he, inl_laterStage, he]
      · obtain ⟨a, ha, -⟩ := laterRes_inr ρ h.1 e hk
        obtain ⟨b, hb, e₁⟩ := h.2.2 e k a hk ha
        rw [← Category.assoc, e₁, inr_laterStage, hb.stage, hk]
    have hb : w' ≫ laterBase A = w ≫ laterBase A := by
      refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
      · rw [← Category.assoc, h.2.1 e he, inl_laterBase, Category.assoc]
      · obtain ⟨a, ha, -⟩ := laterRes_inr ρ h.1 e hk
        obtain ⟨b, hb, e₁⟩ := h.2.2 e k a hk ha
        rw [← Category.assoc, e₁, inr_laterBase, hb.base, ← Category.assoc, ha, inr_laterBase]
    have hle : 𝒩.le.Factors (lift k m) := by rw [← hm]; exact h'.1
    refine ⟨𝒩.le_trans hle h.1, fun S e he => ?_, fun S e j a hj ha => ?_⟩
    · rw [h'.2.1 e he, Category.assoc e w', hb, Category.assoc e w]
    · have hle' := 𝒩.le_precomp hle e
      rw [hj] at hle'
      obtain ⟨i, hi, -⟩ := 𝒩.exists_pred_of_succ_le hle'
      obtain ⟨b, hr, hb'⟩ := h.2.2 e i a hi ha
      obtain ⟨c, hr', hc⟩ := h'.2.2 e j b hj hb'
      exact ⟨c, hr.trans hr', hc⟩

end Object

/-- **The later diagram** `▷A`, with `(▷A)₀ = X` and `(▷A)ₙ₊₁ = Aₙ`. -/
def later (A : InverseDiagram 𝒩 X) : InverseDiagram 𝒩 X := ofRelation (isRestriction_later ρ A)

section Elements

variable {A B : InverseDiagram 𝒩 X}

theorem later_res (w : T ⟶ (later ρ A).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (later ρ A).total) :
    (later ρ A).Res w m w' ↔ LaterRes A w m w' :=
  ofRelation_res (isRestriction_later ρ A) w m w'

variable (A) in
/-- The point of `▷A` at stage zero over a point of `X`. -/
def laterZero : X ⟶ (later ρ A).total := (coprod.inl : X ⟶ X ⨿ A.total)

variable (A) in
/-- The element of `▷A` at stage `n + 1` given by an element of `A` at stage `n`. -/
def laterSucc : A.total ⟶ (later ρ A).total := (coprod.inr : A.total ⟶ X ⨿ A.total)

variable (A) in
/-- **The total object of `▷A` is the disjoint union of `X` and the total object of `A`.** -/
theorem later_isDisjointUnion :
    FiniteSums.IsDisjointUnion ρ (laterZero ρ A) (laterSucc ρ A) :=
  FiniteSums.coprod_isDisjointUnion ρ X A.total

instance mono_laterSucc : Mono (laterSucc ρ A) := (later_isDisjointUnion ρ A).mono_right

instance mono_laterZero : Mono (laterZero ρ A) := (later_isDisjointUnion ρ A).mono_left

@[simp] theorem laterZero_stage (x : T ⟶ X) :
    (x ≫ laterZero ρ A) ≫ (later ρ A).stage = 𝒩.zeroAt T := inl_laterStage x

@[simp] theorem laterSucc_stage (a : T ⟶ A.total) :
    (a ≫ laterSucc ρ A) ≫ (later ρ A).stage = (a ≫ A.stage) ≫ 𝒩.succ := inr_laterStage a

@[simp] theorem laterZero_base (x : T ⟶ X) :
    (x ≫ laterZero ρ A) ≫ (later ρ A).base = x := inl_laterBase x

@[simp] theorem laterSucc_base (a : T ⟶ A.total) :
    (a ≫ laterSucc ρ A) ≫ (later ρ A).base = a ≫ A.base := inr_laterBase a

/-- **`(▷A)₀ = X`**: an element at stage zero is its base point. -/
theorem later_zero {w : T ⟶ (later ρ A).total} (h : w ≫ (later ρ A).stage = 𝒩.zeroAt T) :
    w = (w ≫ (later ρ A).base) ≫ laterZero ρ A := eq_inl_of_laterStage ρ h

/-- **`(▷A)ₙ₊₁ = Aₙ`**. -/
theorem later_succ {w : T ⟶ (later ρ A).total} {n : T ⟶ 𝒩.N}
    (h : w ≫ (later ρ A).stage = n ≫ 𝒩.succ) :
    ∃ a : T ⟶ A.total, w = a ≫ laterSucc ρ A ∧ a ≫ A.stage = n :=
  exists_inr_of_laterStage ρ h

/-- The restriction to stage zero is the base point. -/
theorem later_res_zero (w : T ⟶ (later ρ A).total) : (later ρ A).Res w (𝒩.zeroAt T)
    ((w ≫ (later ρ A).base) ≫ laterZero ρ A) := by
  obtain ⟨w', hw'⟩ := exists_res (A := later ρ A) (a := w) (𝒩.zero_le _)
  have e := later_zero ρ hw'.stage
  rw [hw'.base] at e
  rwa [← e]

/-- The restriction `(▷A)ₙ₊₁ → (▷A)ₖ₊₁` is the restriction `Aₙ → Aₖ`. -/
theorem later_res_inr {a b : T ⟶ A.total} {k : T ⟶ 𝒩.N} (h : A.Res a k b) :
    (later ρ A).Res (a ≫ laterSucc ρ A) (k ≫ 𝒩.succ) (b ≫ laterSucc ρ A) := by
  rw [later_res]
  refine ⟨?_, fun S e he => ?_, fun S e j a' hj ha' => ⟨e ≫ b, ?_, ?_⟩⟩
  · have hs : (a ≫ laterSucc ρ A) ≫ laterStage A = (a ≫ A.stage) ≫ 𝒩.succ := inr_laterStage a
    rw [hs, 𝒩.succ_le_succ_iff]
    exact h.le
  · exact FiniteSums.eq_of_degenerate (𝒩.degenerate_of_zero_eq_succ ρ (n := e ≫ k) (by
      rw [← he, Category.assoc])) _ _
  · have e₁ : e ≫ k = j := (cancel_mono 𝒩.succ).mp (by rw [← hj, Category.assoc])
    have e₂ : e ≫ a = a' := (cancel_mono (laterSucc ρ A)).mp (by
      rw [Category.assoc, ha']
      rfl)
    rw [← e₁, ← e₂]
    exact h.comp e
  · rw [← Category.assoc]
    rfl

/-- A restriction in `▷A` to a positive stage is a restriction in `A`. -/
theorem later_res_succ {a : T ⟶ A.total} {k : T ⟶ 𝒩.N} {w : T ⟶ (later ρ A).total}
    (h : (later ρ A).Res (a ≫ laterSucc ρ A) (k ≫ 𝒩.succ) w) :
    ∃ b, A.Res a k b ∧ w = b ≫ laterSucc ρ A := by
  have hle := h.le
  rw [laterSucc_stage, 𝒩.succ_le_succ_iff] at hle
  obtain ⟨b, hb⟩ := exists_res hle
  exact ⟨b, hb, h.unique (later_res_inr ρ hb)⟩

/-! ## Functoriality -/

/-- `▷f`, which is the identity at stage zero and `fₙ` at stage `n + 1`. -/
def laterMap (f : A ⟶ B) : later ρ A ⟶ later ρ B where
  arrow := (coprod.map (𝟙 X) f.arrow : X ⨿ A.total ⟶ X ⨿ B.total)
  stage := by
    change coprod.map (𝟙 X) f.arrow ≫ laterStage B = laterStage A
    rw [laterStage, laterStage, coprod.map_desc, Category.id_comp, ← Category.assoc, f.stage]
  base := by
    change coprod.map (𝟙 X) f.arrow ≫ laterBase B = laterBase A
    rw [laterBase, laterBase, coprod.map_desc, Category.id_comp, f.base]
  natural T w w' m h := by
    have hb : ∀ {T : C} (w : T ⟶ X ⨿ A.total),
        (w ≫ coprod.map (𝟙 X) f.arrow) ≫ laterBase B = w ≫ laterBase A := by
      intro T w
      rw [laterBase, laterBase, Category.assoc, coprod.map_desc, Category.id_comp, f.base]
    have hs : (w ≫ coprod.map (𝟙 X) f.arrow) ≫ laterStage B = w ≫ laterStage A := by
      rw [laterStage, laterStage, Category.assoc, coprod.map_desc, Category.id_comp,
        ← Category.assoc f.arrow, f.stage]
    have hr := (later_res ρ w m w').mp h
    rw [later_res]
    refine ⟨?_, fun S e he => ?_, fun S e k b hk hw => ?_⟩
    · change 𝒩.le.Factors (lift m ((w ≫ coprod.map (𝟙 X) f.arrow) ≫ laterStage B))
      rw [hs]
      exact hr.1
    · change e ≫ w' ≫ coprod.map (𝟙 X) f.arrow =
        ((e ≫ w ≫ coprod.map (𝟙 X) f.arrow) ≫ laterBase B) ≫ coprod.inl
      rw [← Category.assoc e w, hb, ← Category.assoc, hr.2.1 e he, Category.assoc _ coprod.inl,
        coprod.inl_map, Category.id_comp]
    · obtain ⟨a, ha, -⟩ := laterRes_inr ρ hr.1 e hk
      obtain ⟨a', hr', ha'⟩ := hr.2.2 e k a hk ha
      have := (FiniteSums.coprod_isDisjointUnion ρ X B.total).mono_right
      have eb : a ≫ f.arrow = b :=
        (cancel_mono (coprod.inr : B.total ⟶ X ⨿ B.total)).mp (by
          rw [← hw, Category.assoc, ← coprod.inr_map (𝟙 X) f.arrow, ← Category.assoc, ← ha,
            Category.assoc])
      refine ⟨a' ≫ f.arrow, by rw [← eb]; exact f.natural hr', ?_⟩
      change e ≫ w' ≫ coprod.map (𝟙 X) f.arrow = _
      rw [← Category.assoc, ha', Category.assoc, coprod.inr_map, Category.assoc]

@[reassoc] theorem laterZero_map (f : A ⟶ B) :
    laterZero ρ A ≫ (laterMap ρ f).arrow = laterZero ρ B :=
  (coprod.inl_map _ _).trans (Category.id_comp _)

@[reassoc] theorem laterSucc_map (f : A ⟶ B) :
    laterSucc ρ A ≫ (laterMap ρ f).arrow = f.arrow ≫ laterSucc ρ B := coprod.inr_map _ _

variable (X 𝒩) in
/-- **The later functor** `▷` on inverse diagrams over `X`. -/
def laterFunctor : InverseDiagram 𝒩 X ⥤ InverseDiagram 𝒩 X where
  obj A := later ρ A
  map f := laterMap ρ f
  map_id A := hom_ext (coprod.map_id_id)
  map_comp f g := hom_ext ((later_isDisjointUnion ρ _).hom_ext
    (by rw [comp_arrow, laterZero_map, laterZero_map_assoc, laterZero_map])
    (by rw [comp_arrow, laterSucc_map, laterSucc_map_assoc, laterSucc_map, comp_arrow,
      Category.assoc]))

/-! ## The pointing -/

theorem exists_next (A : InverseDiagram 𝒩 X) :
    ∃ w, (later ρ A).Res (laterSucc ρ A) A.stage w := by
  refine exists_res ?_
  have h := laterSucc_stage ρ (𝟙 A.total)
  rw [Category.id_comp, Category.id_comp] at h
  rw [h]
  exact 𝒩.le_succ (𝒩.le_refl _)

variable (A) in
/-- The arrow of `next`. -/
def nextArrow : A.total ⟶ (later ρ A).total := (exists_next ρ A).choose

/-- `next a` is the restriction of `a ∈ (▷A)ₙ₊₁` to stage `n`. -/
theorem nextArrow_res (a : T ⟶ A.total) :
    (later ρ A).Res (a ≫ laterSucc ρ A) (a ≫ A.stage) (a ≫ nextArrow ρ A) :=
  (exists_next ρ A).choose_spec.comp a

/-- **The pointing** `next : A → ▷A`. -/
def next (A : InverseDiagram 𝒩 X) : A ⟶ later ρ A where
  arrow := nextArrow ρ A
  stage := by
    have h := (nextArrow_res ρ (𝟙 A.total)).stage
    rwa [Category.id_comp, Category.id_comp] at h
  base := by
    have h := (nextArrow_res ρ (𝟙 A.total)).base
    rwa [laterSucc_base, Category.id_comp, Category.id_comp] at h
  natural T a b m h := by
    have h₁ := nextArrow_res ρ b
    rw [h.stage] at h₁
    exact (nextArrow_res ρ a).through h.le ((later_res_inr ρ h).trans h₁)

/-- **The components of `next` are the adjacent restrictions** of `▷A`: `next a` is the restriction
of the element `a` at stage `n + 1` to stage `n`. -/
theorem next_res (a : T ⟶ A.total) :
    (later ρ A).Res (a ≫ laterSucc ρ A) (a ≫ A.stage) (a ≫ (next ρ A).arrow) := nextArrow_res ρ a

/-- `next₀` is the base point. -/
theorem next_zero {a : T ⟶ A.total} (h : a ≫ A.stage = 𝒩.zeroAt T) :
    a ≫ (next ρ A).arrow = (a ≫ A.base) ≫ laterZero ρ A := by
  have e := later_zero ρ (A := A) (w := a ≫ (next ρ A).arrow) (by rw [stage_comp, h])
  rwa [base_comp] at e

/-- `nextₙ₊₁ : Aₙ₊₁ → Aₙ` is the restriction. -/
theorem next_succ {a b : T ⟶ A.total} {n : T ⟶ 𝒩.N} (h : a ≫ A.stage = n ≫ 𝒩.succ)
    (hb : A.Res a n b) : a ≫ (next ρ A).arrow = b ≫ laterSucc ρ A := by
  have e := next_res ρ a
  rw [h] at e
  exact e.unique (later_res_inr ρ hb)

/-- The pointing is natural. -/
theorem next_natural (f : A ⟶ B) : f ≫ next ρ B = next ρ A ≫ laterMap ρ f := by
  apply hom_ext
  have h₁ := next_res ρ f.arrow
  have h₂ := (laterMap ρ f).natural (next_res ρ (𝟙 A.total))
  rw [Category.assoc, laterSucc_map, Category.id_comp, Category.id_comp, Category.id_comp] at h₂
  rw [f.stage] at h₁
  exact h₁.unique h₂

variable (X 𝒩) in
/-- **The pointing as a natural transformation** `next : 1 → ▷`. -/
def nextNat : 𝟭 (InverseDiagram 𝒩 X) ⟶ laterFunctor ρ X 𝒩 where
  app A := next ρ A
  naturality _ _ f := next_natural ρ f

end Elements

end InverseDiagram

end EffectiveDomainTheory
