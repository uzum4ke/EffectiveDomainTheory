import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSlices

/-!
# Sums of inverse diagrams (§34.7)

The functor `Ψ_f(E) = ΔP_Y + Σ_{Δc_X} (Δν)* E` uses two kinds of sums in the temporal slices.

* **Dependent sums** (`InverseDiagram.dependentSum`). For `c : X' → X`, the diagram `Σ_{Δc} A` has
  the same stages as `A`, over the base points `c(x')`. It is left adjoint to substitution along `c`
  (`InverseDiagram.dependentSumAdj`).
* **Binary coproducts** (`InverseDiagram.sum`). The stages of `A + B` are the coproducts of the
  stages over `X`, and restriction acts on each summand (`InverseDiagram.sumIsColimit`).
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
variable {S T X X' : C} {𝒩 : NumeralObject C}

/-- A commutative square is a pullback when it has the universal property for elements. -/
theorem isPullback_of_elements {D : Type*} [Category D] {P A B E : D} {p : P ⟶ A} {q : P ⟶ B}
    {a : A ⟶ E} {b : B ⟶ E} (w : p ≫ a = q ≫ b)
    (h : ∀ (T : D) (x : T ⟶ A) (y : T ⟶ B), x ≫ a = y ≫ b →
      ∃ t : T ⟶ P, t ≫ p = x ∧ t ≫ q = y ∧ ∀ t' : T ⟶ P, t' ≫ p = x → t' ≫ q = y → t' = t) :
    IsPullback p q a b :=
  ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (h _ s.fst s.snd s.condition).choose)
    (fun s => (h _ s.fst s.snd s.condition).choose_spec.1)
    (fun s => (h _ s.fst s.snd s.condition).choose_spec.2.1)
    fun s m h₁ h₂ => (h _ s.fst s.snd s.condition).choose_spec.2.2 m h₁ h₂⟩⟩

namespace InverseDiagram

/-! ## Dependent sums -/

section DependentSum

variable (c : X' ⟶ X)

/-- **The dependent sum** `Σ_{Δc} A` along `c : X' → X`. -/
def dependentSum (A : InverseDiagram 𝒩 X') : InverseDiagram 𝒩 X where
  total := A.total
  stage := A.stage
  base := A.base ≫ c
  restrict := A.restrict
  restrict_stage := A.restrict_stage
  restrict_base := by
    rw [← Category.assoc, A.restrict_base]
    simp only [Category.assoc]
  restrict_self := A.restrict_self
  restrict_trans := A.restrict_trans

theorem dependentSum_res (A : InverseDiagram 𝒩 X') (a : T ⟶ A.total) (m : T ⟶ 𝒩.N)
    (b : T ⟶ A.total) : (dependentSum c A).Res a m b ↔ A.Res a m b := Iff.rfl

/-- `Σ_{Δc}` on morphisms. -/
def dependentSumMap {A B : InverseDiagram 𝒩 X'} (f : A ⟶ B) :
    dependentSum c A ⟶ dependentSum c B where
  arrow := f.arrow
  stage := f.stage
  base := by
    change f.arrow ≫ B.base ≫ c = A.base ≫ c
    rw [← Category.assoc, f.base]
  natural := f.natural

variable (𝒩) in
/-- `Σ_{Δc}` as a functor. -/
def dependentSumFunctor : InverseDiagram 𝒩 X' ⥤ InverseDiagram 𝒩 X where
  obj A := dependentSum c A
  map f := dependentSumMap c f
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- Maps `Σ_{Δc} A → B` are maps `A → c*B`. -/
def dependentSumEquiv (A : InverseDiagram 𝒩 X') (B : InverseDiagram 𝒩 X) :
    (dependentSum c A ⟶ B) ≃ (A ⟶ baseChange c B) where
  toFun g := toBaseChange c g.arrow g.stage g.base g.natural
  invFun k :=
    { arrow := (k.arrow ≫ baseProj c B : A.total ⟶ B.total)
      stage := by rw [Category.assoc, baseProj_stage, k.stage]; rfl
      base := by rw [Category.assoc, baseProj_base, ← Category.assoc, k.base]; rfl
      natural := fun T a b m h => by
        rw [← Category.assoc, ← Category.assoc]
        exact baseProj_res c (k.natural h) }
  left_inv g := hom_ext (toBaseChange_proj c _ _ _ _)
  right_inv k := hom_ext_proj c (toBaseChange_proj c _ _ _ _)

variable (𝒩) in
/-- **The dependent sum is left adjoint to substitution.** -/
def dependentSumAdj : dependentSumFunctor 𝒩 c ⊣ baseChangeFunctor 𝒩 c :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B => dependentSumEquiv c A B
      homEquiv_naturality_left_symm := fun f g => hom_ext (Category.assoc _ _ _)
      homEquiv_naturality_right := fun {A B B'} f g => hom_ext_proj c (by
        refine (toBaseChange_proj c (f ≫ g).arrow (f ≫ g).stage (f ≫ g).base
          (f ≫ g).natural).trans ?_
        have h₁ := baseChangeMap_proj c g
        have h₂ := toBaseChange_proj c f.arrow f.stage f.base f.natural
        change f.arrow ≫ g.arrow = ((toBaseChange c f.arrow f.stage f.base f.natural).arrow ≫
          (baseChangeMap c g).arrow) ≫ baseProj c B'
        rw [Category.assoc, h₁, ← Category.assoc, h₂]) }

end DependentSum

/-! ## Binary coproducts -/

section Sum

variable [HasFiniteCoproducts C] (A B : InverseDiagram 𝒩 X)

/-- The stage in a coproduct. -/
def sumStage : A.total ⨿ B.total ⟶ 𝒩.N := coprod.desc A.stage B.stage

/-- The base point in a coproduct. -/
def sumBase : A.total ⨿ B.total ⟶ X := coprod.desc A.base B.base

/-- Restriction in a coproduct, on each summand. -/
def SumRes ⦃T : C⦄ (w : T ⟶ A.total ⨿ B.total) (m : T ⟶ 𝒩.N) (w' : T ⟶ A.total ⨿ B.total) :
    Prop :=
  (∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total), e ≫ w = a ≫ coprod.inl →
    ∃ a', A.Res a (e ≫ m) a' ∧ e ≫ w' = a' ≫ coprod.inl) ∧
  ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ B.total), e ≫ w = b ≫ coprod.inr →
    ∃ b', B.Res b (e ≫ m) b' ∧ e ≫ w' = b' ≫ coprod.inr

variable {A B}

theorem inl_sumStage (a : T ⟶ A.total) : (a ≫ coprod.inl) ≫ sumStage A B = a ≫ A.stage := by
  rw [Category.assoc, sumStage, coprod.inl_desc]

theorem inr_sumStage (b : T ⟶ B.total) : (b ≫ coprod.inr) ≫ sumStage A B = b ≫ B.stage := by
  rw [Category.assoc, sumStage, coprod.inr_desc]

theorem inl_sumBase (a : T ⟶ A.total) : (a ≫ coprod.inl) ≫ sumBase A B = a ≫ A.base := by
  rw [Category.assoc, sumBase, coprod.inl_desc]

theorem inr_sumBase (b : T ⟶ B.total) : (b ≫ coprod.inr) ≫ sumBase A B = b ≫ B.base := by
  rw [Category.assoc, sumBase, coprod.inr_desc]

include ρ in
theorem isRestriction_sum (A B : InverseDiagram 𝒩 X) :
    IsRestriction (A.total ⨿ B.total) (sumStage A B) (sumBase A B) (SumRes A B) where
  comp S T e w w' m h := by
    refine ⟨fun S' d a ha => ?_, fun S' d b hb => ?_⟩
    · rw [← Category.assoc] at ha ⊢
      obtain ⟨a', hr, ha'⟩ := h.1 (d ≫ e) a ha
      exact ⟨a', hr, by rwa [Category.assoc] at ha'⟩
    · rw [← Category.assoc] at hb ⊢
      obtain ⟨b', hr, hb'⟩ := h.2 (d ≫ e) b hb
      exact ⟨b', hr, by rwa [Category.assoc] at hb'⟩
  ex T w m h := by
    have U := FiniteSums.coprod_isDisjointUnion ρ A.total B.total
    have := U.mono_left
    have := U.mono_right
    obtain ⟨w', h₁, h₂⟩ := U.exists_cases (D := A.total ⨿ B.total) w
      (P₁ := fun S e b => ∀ ⦃S' : C⦄ (d : S' ⟶ S) (a : S' ⟶ A.total),
        (d ≫ e) ≫ w = a ≫ coprod.inl →
          ∃ a', A.Res a ((d ≫ e) ≫ m) a' ∧ d ≫ b = a' ≫ coprod.inl)
      (P₂ := fun S e b => ∀ ⦃S' : C⦄ (d : S' ⟶ S) (a : S' ⟶ B.total),
        (d ≫ e) ≫ w = a ≫ coprod.inr →
          ∃ a', B.Res a ((d ≫ e) ≫ m) a' ∧ d ≫ b = a' ≫ coprod.inr)
      (fun S S' e d b hb S'' d' a ha => by
        rw [← Category.assoc] at ha ⊢
        rw [← Category.assoc]
        exact hb (d' ≫ d) a ha)
      (fun S S' e d b hb S'' d' a ha => by
        rw [← Category.assoc] at ha ⊢
        rw [← Category.assoc]
        exact hb (d' ≫ d) a ha)
      (fun S e a ha => by
        obtain ⟨a', ha'⟩ := exists_res (A := A) (a := a) (m := e ≫ m) (by
          rw [← inl_sumStage (B := B) a, ← ha, Category.assoc]
          exact 𝒩.le_precomp h e)
        refine ⟨a' ≫ coprod.inl, fun S' d a₁ ha₁ => ⟨d ≫ a', ?_, by rw [Category.assoc]⟩⟩
        have e₁ : d ≫ a = a₁ := (cancel_mono (coprod.inl : A.total ⟶ A.total ⨿ B.total)).mp (by
          rw [← ha₁, Category.assoc, Category.assoc, ha])
        rw [← e₁, Category.assoc]
        exact ha'.comp d)
      (fun S e a ha => by
        obtain ⟨a', ha'⟩ := exists_res (A := B) (a := a) (m := e ≫ m) (by
          rw [← inr_sumStage (A := A) a, ← ha, Category.assoc]
          exact 𝒩.le_precomp h e)
        refine ⟨a' ≫ coprod.inr, fun S' d a₁ ha₁ => ⟨d ≫ a', ?_, by rw [Category.assoc]⟩⟩
        have e₁ : d ≫ a = a₁ := (cancel_mono (coprod.inr : B.total ⟶ A.total ⨿ B.total)).mp (by
          rw [← ha₁, Category.assoc, Category.assoc, ha])
        rw [← e₁, Category.assoc]
        exact ha'.comp d)
    refine ⟨w', fun S e a ha => ?_, fun S e b hb => ?_⟩
    · have k := h₁ e a ha (𝟙 S) a (by rwa [Category.id_comp])
      rwa [Category.id_comp, Category.id_comp] at k
    · have k := h₂ e b hb (𝟙 S) b (by rwa [Category.id_comp])
      rwa [Category.id_comp, Category.id_comp] at k
  unique T w b c m h h' := by
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).hom_ext_cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a₁, hr₁, e₁⟩ := h.1 e a ha
      obtain ⟨a₂, hr₂, e₂⟩ := h'.1 e a ha
      rw [e₁, e₂, hr₁.unique hr₂]
    · obtain ⟨a₁, hr₁, e₁⟩ := h.2 e a ha
      obtain ⟨a₂, hr₂, e₂⟩ := h'.2 e a ha
      rw [e₁, e₂, hr₁.unique hr₂]
  le T w w' m h := by
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a₁, hr₁, -⟩ := h.1 e a ha
      rw [comp_lift, ← Category.assoc, ha, inl_sumStage]
      exact hr₁.le
    · obtain ⟨a₁, hr₁, -⟩ := h.2 e a ha
      rw [comp_lift, ← Category.assoc, ha, inr_sumStage]
      exact hr₁.le
  stage T w w' m h := by
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).hom_ext_cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a₁, hr₁, e₁⟩ := h.1 e a ha
      rw [← Category.assoc, e₁, inl_sumStage, hr₁.stage]
    · obtain ⟨a₁, hr₁, e₁⟩ := h.2 e a ha
      rw [← Category.assoc, e₁, inr_sumStage, hr₁.stage]
  base T w w' m h := by
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).hom_ext_cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a₁, hr₁, e₁⟩ := h.1 e a ha
      rw [← Category.assoc, e₁, inl_sumBase, hr₁.base, ← Category.assoc, ha, inl_sumBase]
    · obtain ⟨a₁, hr₁, e₁⟩ := h.2 e a ha
      rw [← Category.assoc, e₁, inr_sumBase, hr₁.base, ← Category.assoc, ha, inr_sumBase]
  refl T w := by
    refine ⟨fun S e a ha => ⟨a, ?_, ha⟩, fun S e a ha => ⟨a, ?_, ha⟩⟩
    · rw [← Category.assoc, ha, inl_sumStage]
      exact Res.refl a
    · rw [← Category.assoc, ha, inr_sumStage]
      exact Res.refl a
  trans T w w' w'' m k h h' := by
    refine ⟨fun S e a ha => ?_, fun S e a ha => ?_⟩
    · obtain ⟨a₁, hr₁, e₁⟩ := h.1 e a ha
      obtain ⟨a₂, hr₂, e₂⟩ := h'.1 e a₁ e₁
      exact ⟨a₂, hr₁.trans hr₂, e₂⟩
    · obtain ⟨a₁, hr₁, e₁⟩ := h.2 e a ha
      obtain ⟨a₂, hr₂, e₂⟩ := h'.2 e a₁ e₁
      exact ⟨a₂, hr₁.trans hr₂, e₂⟩

variable (A B) in
/-- **The coproduct of inverse diagrams over `X`**, formed at each stage. -/
def sum : InverseDiagram 𝒩 X := ofRelation (isRestriction_sum ρ A B)

theorem sum_res (w : T ⟶ (sum ρ A B).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (sum ρ A B).total) :
    (sum ρ A B).Res w m w' ↔ SumRes A B w m w' := ofRelation_res (isRestriction_sum ρ A B) w m w'

variable (A B) in
/-- The left injection. -/
def sumInl : A ⟶ sum ρ A B where
  arrow := (coprod.inl : A.total ⟶ A.total ⨿ B.total)
  stage := coprod.inl_desc _ _
  base := coprod.inl_desc _ _
  natural T a a' m h := by
    have U := FiniteSums.coprod_isDisjointUnion ρ A.total B.total
    have := U.mono_left
    refine (sum_res ρ _ m _).mpr ⟨fun S e a₁ ha => ⟨e ≫ a', ?_, by rw [Category.assoc]⟩,
      fun S e b hb => ?_⟩
    · have e₁ : e ≫ a = a₁ := (cancel_mono (coprod.inl : A.total ⟶ A.total ⨿ B.total)).mp (by
        rw [← ha, Category.assoc])
      rw [← e₁]
      exact h.comp e
    · have hd : Truth.Degenerate ρ S := U.disjoint (e ≫ a) b (by rw [← hb, Category.assoc])
      obtain ⟨b', hb'⟩ := exists_res (A := B) (a := b) (m := e ≫ m) (by
        have k := 𝒩.le_refl (e ≫ m)
        rw [FiniteSums.eq_of_degenerate hd (e ≫ m) (b ≫ B.stage)] at k ⊢
        exact k)
      exact ⟨b', hb', FiniteSums.eq_of_degenerate hd _ _⟩

variable (A B) in
/-- The right injection. -/
def sumInr : B ⟶ sum ρ A B where
  arrow := (coprod.inr : B.total ⟶ A.total ⨿ B.total)
  stage := coprod.inr_desc _ _
  base := coprod.inr_desc _ _
  natural T a a' m h := by
    have U := FiniteSums.coprod_isDisjointUnion ρ A.total B.total
    have := U.mono_right
    refine (sum_res ρ _ m _).mpr ⟨fun S e b hb => ?_,
      fun S e a₁ ha => ⟨e ≫ a', ?_, by rw [Category.assoc]⟩⟩
    · have hd : Truth.Degenerate ρ S := U.disjoint b (e ≫ a) (by rw [← hb, Category.assoc])
      obtain ⟨b', hb'⟩ := exists_res (A := A) (a := b) (m := e ≫ m) (by
        have k := 𝒩.le_refl (e ≫ m)
        rw [FiniteSums.eq_of_degenerate hd (e ≫ m) (b ≫ A.stage)] at k ⊢
        exact k)
      exact ⟨b', hb', FiniteSums.eq_of_degenerate hd _ _⟩
    · have e₁ : e ≫ a = a₁ := (cancel_mono (coprod.inr : B.total ⟶ A.total ⨿ B.total)).mp (by
        rw [← ha, Category.assoc])
      rw [← e₁]
      exact h.comp e

variable (A B) in
/-- The total object of `A + B` is the disjoint union of the total objects. -/
theorem sum_isDisjointUnion :
    FiniteSums.IsDisjointUnion ρ (sumInl ρ A B).arrow (sumInr ρ A B).arrow :=
  FiniteSums.coprod_isDisjointUnion ρ A.total B.total

variable {D : InverseDiagram 𝒩 X}

/-- The morphism out of a coproduct with given components. -/
def sumDesc (f : A ⟶ D) (g : B ⟶ D) : sum ρ A B ⟶ D where
  arrow := (coprod.desc f.arrow g.arrow : A.total ⨿ B.total ⟶ D.total)
  stage := by
    change coprod.desc f.arrow g.arrow ≫ D.stage = coprod.desc A.stage B.stage
    rw [coprod.desc_comp, f.stage, g.stage]
  base := by
    change coprod.desc f.arrow g.arrow ≫ D.base = coprod.desc A.base B.base
    rw [coprod.desc_comp, f.base, g.base]
  natural T w w' m h := by
    have hr := (sum_res ρ w m w').mp h
    have hs : (w' ≫ (coprod.desc f.arrow g.arrow : A.total ⨿ B.total ⟶ D.total)) ≫ D.stage =
        m := by
      rw [Category.assoc, coprod.desc_comp, f.stage, g.stage]
      exact h.stage
    rw [← hs, ← factors_resLocus]
    refine (FiniteSums.coprod_isDisjointUnion ρ A.total B.total).cases w
      (fun S e a ha => ?_) (fun S e a ha => ?_)
    · obtain ⟨a', hr', e'⟩ := hr.1 e a ha
      rw [comp_lift, factors_resLocus, Category.assoc e, hs, ← Category.assoc, ← Category.assoc,
        ha, e', Category.assoc, Category.assoc, coprod.inl_desc]
      exact f.natural hr'
    · obtain ⟨a', hr', e'⟩ := hr.2 e a ha
      rw [comp_lift, factors_resLocus, Category.assoc e, hs, ← Category.assoc, ← Category.assoc,
        ha, e', Category.assoc, Category.assoc, coprod.inr_desc]
      exact g.natural hr'

@[reassoc] theorem sumInl_desc (f : A ⟶ D) (g : B ⟶ D) : sumInl ρ A B ≫ sumDesc ρ f g = f :=
  hom_ext (coprod.inl_desc _ _)

@[reassoc] theorem sumInr_desc (f : A ⟶ D) (g : B ⟶ D) : sumInr ρ A B ≫ sumDesc ρ f g = g :=
  hom_ext (coprod.inr_desc _ _)

theorem sum_hom_ext {f g : sum ρ A B ⟶ D} (h₁ : sumInl ρ A B ≫ f = sumInl ρ A B ≫ g)
    (h₂ : sumInr ρ A B ≫ f = sumInr ρ A B ≫ g) : f = g :=
  hom_ext ((sum_isDisjointUnion ρ A B).hom_ext (congrArg Hom.arrow h₁) (congrArg Hom.arrow h₂))

variable (A B) in
/-- **`A + B` is the coproduct of inverse diagrams over `X`.** -/
def sumIsColimit : IsColimit (BinaryCofan.mk (sumInl ρ A B) (sumInr ρ A B)) :=
  BinaryCofan.isColimitMk (fun s => sumDesc ρ s.inl s.inr) (fun _ => sumInl_desc ρ _ _)
    (fun _ => sumInr_desc ρ _ _) fun _ _ h₁ h₂ => sum_hom_ext ρ
      (h₁.trans (sumInl_desc ρ _ _).symm) (h₂.trans (sumInr_desc ρ _ _).symm)

/-- The coproduct of morphisms. -/
def sumMap {A' B' : InverseDiagram 𝒩 X} (f : A ⟶ A') (g : B ⟶ B') :
    sum ρ A B ⟶ sum ρ A' B' := sumDesc ρ (f ≫ sumInl ρ A' B') (g ≫ sumInr ρ A' B')

end Sum

end InverseDiagram

end EffectiveDomainTheory
