import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedConway
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials

/-!
# Guarded Conway identities and guarded trace of inverse diagrams (Theorem 34.19)

* The unique guarded fixed points of Theorem 34.19 form a guarded fixed-point operator for
  `next : 1 → ▷`, in inverse diagrams over every `X` (`InverseDiagram.guardedFixedPoints`). So the
  guarded Conway identities hold: they are the theorems of `GuardedFixedPoints`.
* The guarded cartesian trace is `InverseDiagram.guardedTrace`.
* The later functor preserves finite products: `▷(A × B) ≅ ▷A × ▷B`
  (`InverseDiagram.isIso_laterComparison`) and `▷1 ≅ 1` (`InverseDiagram.laterTopIso`). Hence
  simultaneous recursion and the trace at a product have their usual form.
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

variable (X 𝒩) in
/-- **The guarded fixed-point operator** `h ↦ h♯` of inverse diagrams over `X`, with the guarded
Conway identities. -/
def guardedFixedPoints : GuardedFixedPoints (laterFunctor ρ X 𝒩) (nextNat ρ X 𝒩) where
  dagger F := sharp ρ F
  fixed F := sharp_equation ρ F
  unique _ _ hg := eq_sharp hg

variable (X 𝒩) in
/-- **The guarded cartesian trace** of inverse diagrams over `X`. -/
def guardedTrace : GuardedTrace (laterFunctor ρ X 𝒩) (nextNat ρ X 𝒩) :=
  (guardedFixedPoints ρ X 𝒩).trace

variable {A B : InverseDiagram 𝒩 X}

/-! ## The later functor preserves products -/

/-- The elements of `▷(A × B)` are the pairs of elements of `▷A` and `▷B`. -/
theorem exists_later_pair {w₁ : T ⟶ (later ρ A).total} {w₂ : T ⟶ (later ρ B).total}
    (hs : w₁ ≫ (later ρ A).stage = w₂ ≫ (later ρ B).stage)
    (hb : w₁ ≫ (later ρ A).base = w₂ ≫ (later ρ B).base) :
    ∃ w : T ⟶ (later ρ (A ⊗ B)).total, w ≫ (laterMap ρ (fst A B)).arrow = w₁ ∧
      w ≫ (laterMap ρ (snd A B)).arrow = w₂ := by
  obtain ⟨w, h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases
    (D := (later ρ (A ⊗ B)).total) (w₁ ≫ (later ρ A).stage)
    (P₁ := fun S e b => b ≫ (laterMap ρ (fst A B)).arrow = e ≫ w₁ ∧
      b ≫ (laterMap ρ (snd A B)).arrow = e ≫ w₂)
    (P₂ := fun S e b => b ≫ (laterMap ρ (fst A B)).arrow = e ≫ w₁ ∧
      b ≫ (laterMap ρ (snd A B)).arrow = e ≫ w₂)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S e x hx => by
      have h0 : (e ≫ w₁) ≫ (later ρ A).stage = 𝒩.zeroAt S := by
        rw [Category.assoc, hx, toUnit_unique x (toUnit S)]
      have h0' : (e ≫ w₂) ≫ (later ρ B).stage = 𝒩.zeroAt S := by
        rw [Category.assoc, ← hs, ← Category.assoc, h0]
      refine ⟨((e ≫ w₁) ≫ (later ρ A).base) ≫ laterZero ρ (A ⊗ B), ?_, ?_⟩
      · rw [Category.assoc _ (laterZero ρ (A ⊗ B)), laterZero_map, ← later_zero ρ h0]
      · rw [Category.assoc _ (laterZero ρ (A ⊗ B)), laterZero_map, Category.assoc e, hb,
          ← Category.assoc e, ← later_zero ρ h0'])
    (fun S e k hk => by
      obtain ⟨a, ha, hka⟩ := later_succ ρ (w := e ≫ w₁) ((Category.assoc _ _ _).trans hk)
      obtain ⟨b, hb', hkb⟩ := later_succ ρ (w := e ≫ w₂) (n := k) (by
        rw [Category.assoc, ← hs, hk])
      refine ⟨pair a b (hka.trans hkb.symm) ?_ ≫ laterSucc ρ (A ⊗ B), ?_, ?_⟩
      · rw [← laterSucc_base ρ a, ← laterSucc_base ρ b, ← ha, ← hb', Category.assoc, hb,
          Category.assoc]
      · rw [Category.assoc, laterSucc_map, pair_fst_assoc, ha]
      · rw [Category.assoc, laterSucc_map, pair_snd_assoc, hb'])
  refine ⟨w, ?_, ?_⟩
  · refine (𝒩.isDisjointUnion ρ).hom_ext_cases (w₁ ≫ (later ρ A).stage) (fun S e x hx => ?_)
      (fun S e k hk => ?_)
    · rw [← Category.assoc, (h₁ e x hx).1]
    · rw [← Category.assoc, (h₂ e k hk).1]
  · refine (𝒩.isDisjointUnion ρ).hom_ext_cases (w₁ ≫ (later ρ A).stage) (fun S e x hx => ?_)
      (fun S e k hk => ?_)
    · rw [← Category.assoc, (h₁ e x hx).2]
    · rw [← Category.assoc, (h₂ e k hk).2]

theorem later_pair_ext {w w' : T ⟶ (later ρ (A ⊗ B)).total}
    (h₁ : w ≫ (laterMap ρ (fst A B)).arrow = w' ≫ (laterMap ρ (fst A B)).arrow)
    (h₂ : w ≫ (laterMap ρ (snd A B)).arrow = w' ≫ (laterMap ρ (snd A B)).arrow) : w = w' := by
  have hs : w ≫ (later ρ (A ⊗ B)).stage = w' ≫ (later ρ (A ⊗ B)).stage := by
    rw [← stage_comp (laterMap ρ (fst A B)), h₁, stage_comp]
  have hb : w ≫ (later ρ (A ⊗ B)).base = w' ≫ (later ρ (A ⊗ B)).base := by
    rw [← base_comp (laterMap ρ (fst A B)), h₁, base_comp]
  refine 𝒩.hom_ext_on ρ (w ≫ (later ρ (A ⊗ B)).stage) (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [← Category.assoc] at he
    have he' : (e ≫ w') ≫ (later ρ (A ⊗ B)).stage = 𝒩.zeroAt S := by
      rw [Category.assoc, ← hs, ← Category.assoc, he]
    rw [later_zero ρ he, later_zero ρ he', Category.assoc e w, hb, ← Category.assoc e w']
  · obtain ⟨c, hc, -⟩ := later_succ ρ (w := e ≫ w) ((Category.assoc _ _ _).trans hk)
    obtain ⟨c', hc', -⟩ := later_succ ρ (w := e ≫ w') (n := k) (by
      rw [Category.assoc, ← hs, hk])
    rw [hc, hc']
    congr 1
    apply prod_hom_ext
    · apply (cancel_mono (laterSucc ρ A)).mp
      rw [Category.assoc, Category.assoc, ← laterSucc_map, ← Category.assoc, ← Category.assoc,
        ← hc, ← hc', Category.assoc, Category.assoc, h₁]
    · apply (cancel_mono (laterSucc ρ B)).mp
      rw [Category.assoc, Category.assoc, ← laterSucc_map, ← Category.assoc, ← Category.assoc,
        ← hc, ← hc', Category.assoc, Category.assoc, h₂]

variable (A B) in
/-- **`▷(A × B) ≅ ▷A × ▷B`.** -/
theorem exists_laterComparison_inv : ∃ g : (later ρ A ⊗ later ρ B).total ⟶
    (later ρ (A ⊗ B)).total, (laterComparison (laterFunctor ρ X 𝒩) A B).arrow ≫ g = 𝟙 _ ∧
      g ≫ (laterComparison (laterFunctor ρ X 𝒩) A B).arrow = 𝟙 _ := by
  obtain ⟨g, h₁, h₂⟩ := exists_later_pair ρ (A := A) (B := B)
    (w₁ := (fst (later ρ A) (later ρ B)).arrow) (w₂ := (snd (later ρ A) (later ρ B)).arrow)
    ((Hom.stage (fst (later ρ A) (later ρ B))).trans
      (Hom.stage (snd (later ρ A) (later ρ B))).symm)
    ((Hom.base (fst (later ρ A) (later ρ B))).trans
      (Hom.base (snd (later ρ A) (later ρ B))).symm)
  have k₁ : (laterComparison (laterFunctor ρ X 𝒩) A B).arrow ≫
      (fst (later ρ A) (later ρ B)).arrow = (laterMap ρ (fst A B)).arrow :=
    congrArg Hom.arrow (lift_fst ((laterFunctor ρ X 𝒩).map (fst A B))
      ((laterFunctor ρ X 𝒩).map (snd A B)))
  have k₂ : (laterComparison (laterFunctor ρ X 𝒩) A B).arrow ≫
      (snd (later ρ A) (later ρ B)).arrow = (laterMap ρ (snd A B)).arrow :=
    congrArg Hom.arrow (lift_snd ((laterFunctor ρ X 𝒩).map (fst A B))
      ((laterFunctor ρ X 𝒩).map (snd A B)))
  refine ⟨g, later_pair_ext ρ ?_ ?_, prod_hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁]
    exact k₁.trans (Category.id_comp _).symm
  · rw [Category.assoc, h₂]
    exact k₂.trans (Category.id_comp _).symm
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (g ≫ ·) k₁).trans h₁
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (g ≫ ·) k₂).trans h₂

variable (A B) in
/-- The comparison `▷(A × B) ≅ ▷A × ▷B` as an isomorphism. -/
def laterProductIso : later ρ (A ⊗ B) ≅ later ρ A ⊗ later ρ B :=
  isoOfArrow (laterComparison (laterFunctor ρ X 𝒩) A B) (exists_laterComparison_inv ρ A B).choose
    (exists_laterComparison_inv ρ A B).choose_spec.1
    (exists_laterComparison_inv ρ A B).choose_spec.2

/-- **The later functor preserves binary products.** -/
instance isIso_laterComparison : IsIso (laterComparison (laterFunctor ρ X 𝒩) A B) :=
  (laterProductIso ρ A B).isIso_hom

/-- The only element of `▷1` at stage `n` over `x`. -/
theorem exists_later_top (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    ∃ w : T ⟶ (later ρ (top X 𝒩)).total, w ≫ (later ρ (top X 𝒩)).stage = n ∧
      w ≫ (later ρ (top X 𝒩)).base = x := by
  obtain ⟨w, h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases
    (D := (later ρ (top X 𝒩)).total) n
    (P₁ := fun S e b => b ≫ (later ρ (top X 𝒩)).stage = e ≫ n ∧
      b ≫ (later ρ (top X 𝒩)).base = e ≫ x)
    (P₂ := fun S e b => b ≫ (later ρ (top X 𝒩)).stage = e ≫ n ∧
      b ≫ (later ρ (top X 𝒩)).base = e ≫ x)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S e t ht => ⟨(e ≫ x) ≫ laterZero ρ (top X 𝒩), by
      rw [laterZero_stage, ht, toUnit_unique t (toUnit S)], laterZero_base ρ _⟩)
    (fun S e k hk => by
      obtain ⟨c, hc₁, hc₂⟩ : ∃ c : S ⟶ (top X 𝒩).total, c ≫ (top X 𝒩).stage = k ∧
          c ≫ (top X 𝒩).base = e ≫ x :=
        ⟨(lift k (e ≫ x) : S ⟶ 𝒩.N ⊗ X), lift_fst _ _,
          (lift_snd_assoc _ _ _).trans (Category.comp_id _)⟩
      exact ⟨c ≫ laterSucc ρ (top X 𝒩), by rw [laterSucc_stage, hc₁, hk],
        by rw [laterSucc_base, hc₂]⟩)
  refine ⟨w, ?_, ?_⟩
  · refine (𝒩.isDisjointUnion ρ).hom_ext_cases n (fun S e t ht => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, (h₁ e t ht).1]
    · rw [← Category.assoc, (h₂ e k hk).1]
  · refine (𝒩.isDisjointUnion ρ).hom_ext_cases n (fun S e t ht => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, (h₁ e t ht).2]
    · rw [← Category.assoc, (h₂ e k hk).2]

omit [HasFiniteCoproducts C] in
theorem top_ext {w w' : T ⟶ (top X 𝒩).total} (hs : w ≫ (top X 𝒩).stage = w' ≫ (top X 𝒩).stage)
    (hb : w ≫ (top X 𝒩).base = w' ≫ (top X 𝒩).base) : w = w' := by
  have hb' : (w : T ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X = (w' : T ⟶ 𝒩.N ⊗ X) ≫ snd _ _ ≫ 𝟙 X := hb
  rw [Category.comp_id] at hb'
  exact CartesianMonoidalCategory.hom_ext (w : T ⟶ 𝒩.N ⊗ X) w' hs hb'

theorem later_top_ext {w w' : T ⟶ (later ρ (top X 𝒩)).total}
    (hs : w ≫ (later ρ (top X 𝒩)).stage = w' ≫ (later ρ (top X 𝒩)).stage)
    (hb : w ≫ (later ρ (top X 𝒩)).base = w' ≫ (later ρ (top X 𝒩)).base) : w = w' := by
  refine 𝒩.hom_ext_on ρ (w ≫ (later ρ (top X 𝒩)).stage) (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [← Category.assoc] at he
    have he' : (e ≫ w') ≫ (later ρ (top X 𝒩)).stage = 𝒩.zeroAt S := by
      rw [Category.assoc, ← hs, ← Category.assoc, he]
    rw [later_zero ρ he, later_zero ρ he', Category.assoc e w, hb, ← Category.assoc e w']
  · obtain ⟨c, hc, hck⟩ := later_succ ρ (w := e ≫ w) ((Category.assoc _ _ _).trans hk)
    obtain ⟨c', hc', hck'⟩ := later_succ ρ (w := e ≫ w') (n := k) (by
      rw [Category.assoc, ← hs, hk])
    rw [hc, hc', top_ext (hck.trans hck'.symm) (by
      rw [← laterSucc_base ρ c, ← laterSucc_base ρ c', ← hc, ← hc', Category.assoc, hb,
        Category.assoc])]

variable (X 𝒩) in
/-- **`▷1 ≅ 1`.** -/
def laterTopIso : later ρ (top X 𝒩) ≅ top X 𝒩 :=
  have h := exists_later_top ρ (top X 𝒩).stage (top X 𝒩).base
  isoOfArrow (toTop _) h.choose
    (later_top_ext ρ (by rw [Category.assoc, h.choose_spec.1, (toTop _).stage, Category.id_comp])
      (by rw [Category.assoc, h.choose_spec.2, (toTop _).base, Category.id_comp]))
    (top_ext (by rw [Category.assoc, (toTop _).stage, h.choose_spec.1, Category.id_comp])
      (by rw [Category.assoc, (toTop _).base, h.choose_spec.2, Category.id_comp]))

end InverseDiagram

end EffectiveDomainTheory
