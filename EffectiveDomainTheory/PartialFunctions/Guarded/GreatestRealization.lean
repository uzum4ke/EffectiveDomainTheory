import EffectiveDomainTheory.PartialFunctions.IdealDomains
import EffectiveDomainTheory.PartialFunctions.Guarded.AmbientMaps

/-!
# The greatest causal realization (Proposition 36.9)

Let `Z` be the input object and `Y` the output object, given as algebras of `JΣ` with `Y` a domain.
Every map may have a parameter in `X`.

* `InverseDiagram.eventual A` is `E(A)(a) = s_Y(A(ā))`, the eventual output of a causal map `A` at
  the constant history `ā`.
* `InverseDiagram.lastOutput_le_eventual`: `A(x)_n ≤ E(A)(x_n)`.
* **`E(A) ≤ F ⇔ A ≤ Hist F`** (`InverseDiagram.eventual_le_iff`), where `(Hist F)(x)_n = F(x_n)`.
* **`Hist F` is the greatest causal realization of `F`** (`ModelPrinciples.greatest_realization`).
* **`A` realizes `E(A)` precisely when delaying the disclosure of any finite input by any finite
  number of stages leaves its eventual output unchanged**
  (`ModelPrinciples.realizes_eventual_iff`). The finite inputs are the principal ideals, and
  `d_k(a)` (`InverseDiagram.IsDelayed`) is bottom before the stage `k` and `a` from the stage `k`
  on.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D E : OmegaCat ρ}

namespace InverseDiagram

/-! ## The eventual output on constant histories -/

section Eventual

variable {s : Complete X 𝒩 D ⟶ D.carrier} {t : Complete X 𝒩 E ⟶ E.carrier}
variable (t) (A : Causal X 𝒩 D E)

/-- **`E(A)(a) = s_Y(A(ā))`**, the eventual output at a constant history. -/
def eventual : D.carrier ⊗ X ⟶ E.carrier := constantHistory X 𝒩 D ≫ onComplete A ≫ t

variable {t} (ht : IsHistorySup t)
include ht

/-- **`A(x)_n ≤ E(A)(x_n)`**, when the last output map is monotone in the prefix: a prefix is
bounded by the constant prefix at its last entry. -/
theorem lastOutput_le_eventual
    (hA : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix D) (x : T ⟶ X), (𝒩.prefixOrder D).relates w w' →
      E.relates (lastOutput A w x) (lastOutput A w' x)) (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    E.relates (lastOutput A w x) (lift (lastOf w) x ≫ eventual t A) := by
  let φ : T ⟶ Complete X 𝒩 D := lift (lastOf w) x ≫ constantHistory X 𝒩 D
  have hφ : φ ≫ familiesBase ρ _ = x := constantHistory_base _ _
  have h₁ : (𝒩.prefixOrder D).relates w (upTo φ (w ≫ 𝒩.len D)) := by
    refine 𝒩.prefix_le_of_le (upTo_len _ _).symm fun S e i hi => ?_
    have h : entry (e ≫ upTo φ (w ≫ 𝒩.len D)) i = e ≫ lastOf w := by
      rw [comp_upTo, entry_upTo _ hi]
      have k := constantHistory_term (X := X) (𝒩 := 𝒩) (e ≫ lastOf w) (e ≫ x) i
      rwa [← comp_lift, Category.assoc] at k
    rw [h, comp_lastOf]
    exact entry_le_last _ _
  have h₂ := ht.term_le (φ ≫ onComplete A) (w ≫ 𝒩.len D)
  rw [term_onComplete, hφ] at h₂
  have h₃ := E.trans (hA _ _ x h₁) h₂
  rwa [Category.assoc, Category.assoc] at h₃

/-- **`E(A) ≤ F ⇔ A ≤ Hist F`.** -/
theorem eventual_le_iff
    (hA : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix D) (x : T ⟶ X), (𝒩.prefixOrder D).relates w w' →
      E.relates (lastOutput A w x) (lastOutput A w' x))
    (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F) :
    (∀ ⦃T : C⦄ (d : T ⟶ D.carrier) (x : T ⟶ X),
      E.relates (lift d x ≫ eventual t A) (lift d x ≫ F)) ↔
        (histories X 𝒩 E).relates A (historyMap F hF) := by
  rw [below_causal_iff]
  constructor
  · intro h T w x
    rw [lastOutput_historyMap]
    exact E.trans (lastOutput_le_eventual A ht hA w x) (h _ _)
  · intro h T d x
    have k := ht.sup_le ((lift d x ≫ constantHistory X 𝒩 D) ≫ onComplete A) (lift d x ≫ F)
      fun S e n => ?_
    · rwa [Category.assoc, Category.assoc] at k
    · rw [← Category.assoc e, term_onComplete, ← Category.assoc e (lift d x), comp_lift,
        constantHistory_base]
      refine E.trans (h _ _) ?_
      rw [lastOutput_historyMap]
      have l : lastOf (upTo (lift (e ≫ d) (e ≫ x) ≫ constantHistory X 𝒩 D) n) = e ≫ d :=
        constantHistory_term _ _ _
      rw [l, ← comp_lift, Category.assoc]
      exact E.refl _

end Eventual

/-! ## Delayed constant histories -/

/-- The history `d_k(a)`, which is bottom before the stage `k` and `a` from the stage `k` on. -/
structure IsDelayed (b : 𝟙_ C ⟶ D.carrier) (k : T ⟶ 𝒩.N) (a : T ⟶ D.carrier) (x : T ⟶ X)
    (φ : T ⟶ Complete X 𝒩 D) : Prop where
  base : φ ≫ familiesBase ρ _ = x
  before : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift i (e ≫ k)) →
    term (e ≫ φ) i = toUnit S ≫ b
  after : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift (e ≫ k) i) →
    term (e ≫ φ) i = e ≫ a

variable {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)

include hb in
theorem exists_delayed (k : T ⟶ 𝒩.N) (a : T ⟶ D.carrier) (x : T ⟶ X) :
    ∃ φ : T ⟶ Complete X 𝒩 D, IsDelayed b k a x φ := by
  obtain ⟨ψ, -, h₁, h₂⟩ := exists_step (X := X) k (hb a) x
  have hi : 𝒩.IsIncreasing D ((𝒩.succ ▷ T) ≫ terms ψ) := fun S n e => by
    rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, lift_whiskerRight]
    exact terms_increasing ψ (n ≫ 𝒩.succ) e
  obtain ⟨φ, hφ, ht⟩ := exists_history hi x
  have hterm : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      term (e ≫ φ) i = term (e ≫ ψ) (i ≫ 𝒩.succ) := by
    intro S e i
    rw [← terms_app, ht, ← Category.assoc, lift_whiskerRight, terms_app]
  refine ⟨φ, hφ, fun S e i h => ?_, fun S e i h => ?_⟩
  · rw [hterm, h₁ e _ ((𝒩.factors_le_iff_lt _ _).mpr (𝒩.succ_lt_succ h)), comp_toUnit_assoc]
  · rw [hterm, h₂ e _ ((𝒩.factors_le_iff_lt _ _).mp h)]

theorem IsDelayed.comp {k : T ⟶ 𝒩.N} {a : T ⟶ D.carrier} {x : T ⟶ X} {φ : T ⟶ Complete X 𝒩 D}
    (h : IsDelayed b k a x φ) (e : S ⟶ T) :
    IsDelayed b (e ≫ k) (e ≫ a) (e ≫ x) (e ≫ φ) where
  base := by rw [Category.assoc, h.base]
  before V d i hi := by
    rw [← Category.assoc, h.before _ _ (by rwa [Category.assoc])]
  after V d i hi := by
    rw [← Category.assoc, h.after _ _ (by rwa [Category.assoc]), Category.assoc]

/-- The delayed histories are determined by their terms. -/
theorem IsDelayed.unique {k : T ⟶ 𝒩.N} {a : T ⟶ D.carrier} {x : T ⟶ X}
    {φ ψ : T ⟶ Complete X 𝒩 D} (h : IsDelayed b k a x φ) (h' : IsDelayed b k a x ψ) : φ = ψ := by
  refine history_ext (h.base.trans h'.base.symm) fun S e i => ?_
  have key : (graph (𝟙 D.carrier)).Factors (lift (term (e ≫ φ) i) (term (e ≫ ψ) i)) := by
    refine le_lt_cases ρ 𝒩 (e ≫ k) i (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [← Category.assoc] at hd
      rw [comp_lift, comp_term, comp_term, ← Category.assoc, ← Category.assoc, h.after _ _ hd,
        h'.after _ _ hd]
      exact (factors_graph_id _ _).mpr rfl
    · rw [← Category.assoc d e] at hd
      rw [comp_lift, comp_term, comp_term, ← Category.assoc, ← Category.assoc, h.before _ _ hd,
        h'.before _ _ hd]
      exact (factors_graph_id _ _).mpr rfl
  exact (factors_graph_id _ _).mp key

/-- **`s_X(d_k(a)) = a`.** -/
theorem IsDelayed.sup {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (sep : D.IsSeparated) {k : T ⟶ 𝒩.N} {a : T ⟶ D.carrier} {x : T ⟶ X}
    {φ : T ⟶ Complete X 𝒩 D} (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a)
    (h : IsDelayed b k a x φ) : φ ≫ s = a := by
  refine hs.eq_of_term sep φ a k ?_ fun S e n => ?_
  · have k := h.after (𝟙 T) k (by rw [Category.id_comp]; exact 𝒩.le_refl _)
    rw [Category.id_comp, Category.id_comp] at k
    rw [k]
    exact D.refl _
  · refine 𝒩.relates_of_le_cases D (e ≫ k) n (fun V d hd => ?_) fun V d hd => ?_
    · rw [comp_term, ← Category.assoc, h.after _ _ (by rwa [Category.assoc]), Category.assoc]
      exact D.refl _
    · rw [comp_term, ← Category.assoc, h.before _ _ (by rwa [Category.assoc])]
      exact hb _

/-- **The delayed constant histories** `d_k(a)`, in the variables `((k, a), x)`. -/
def delayed : (𝒩.N ⊗ D.carrier) ⊗ X ⟶ Complete X 𝒩 D :=
  (exists_delayed hb (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)).choose

theorem isDelayed_delayed (k : T ⟶ 𝒩.N) (a : T ⟶ D.carrier) (x : T ⟶ X) :
    IsDelayed b k a x (lift (lift k a) x ≫ delayed hb) := by
  have h := (exists_delayed (X := X) hb (fst (𝒩.N ⊗ D.carrier) X ≫ fst _ _)
    (fst _ _ ≫ snd _ _) (snd _ _)).choose_spec.comp (lift (lift k a) x)
  rwa [lift_fst_assoc, lift_fst, lift_fst_assoc, lift_snd, lift_snd] at h

/-- `d_k(x_k) ≤ x` for every history `x`. -/
theorem IsDelayed.term_le (φ : T ⟶ Complete X 𝒩 D) {k : T ⟶ 𝒩.N} {ψ : T ⟶ Complete X 𝒩 D}
    {x : T ⟶ X} (h : IsDelayed b k (term φ k) x ψ)
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ D.carrier), D.relates (toUnit T ≫ b) a) (i : T ⟶ 𝒩.N) :
    D.relates (term ψ i) (term φ i) := by
  refine 𝒩.relates_of_le_cases D k i (fun V d hd => ?_) fun V d hd => ?_
  · rw [comp_term, comp_term, h.after _ _ hd, comp_term]
    exact InverseDiagram.term_mono _ hd
  · rw [comp_term, h.before _ _ hd]
    exact hb _

/-- Histories which are below each other at every stage have prefixes below each other. -/
theorem upTo_relates {φ ψ : T ⟶ Complete X 𝒩 D}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), D.relates (term (e ≫ φ) i) (term (e ≫ ψ) i))
    (n : T ⟶ 𝒩.N) : (𝒩.prefixOrder D).relates (upTo φ n) (upTo ψ n) := by
  refine 𝒩.prefix_le_of_le ((upTo_len _ _).trans (upTo_len _ _).symm) fun S e i hi => ?_
  rw [upTo_len] at hi
  rw [comp_upTo, comp_upTo, entry_upTo _ hi, entry_upTo _ hi]
  exact h e i

end InverseDiagram

/-! ## Proposition 36.9 -/

namespace ModelPrinciples

open InverseDiagram

variable [HasFiniteCoproducts C] (hM : ModelPrinciples ρ σ 𝒩)
variable {Z Y : (Admitted.submonad ρ σ).Algebra} (hY : 𝒩.IsDomain Y.A)
include hM hY

/-- **Every internal `F : Z → Y` has a greatest causal realization in the pointwise order**, given
by `(Hist F)(x)_n = F(x_n)`. -/
theorem greatest_realization (F : Z.A.carrier ⊗ X ⟶ Y.A.carrier) :
    Realizes (historySup X hM.overt Z) (historySup X hM.overt Y)
        (historyMap F (hM.isMonotoneOver hY F)) F ∧
      ∀ A : Causal X 𝒩 Z.A Y.A,
        Realizes (historySup X hM.overt Z) (historySup X hM.overt Y) A F →
          (histories X 𝒩 Y.A).relates A (historyMap F (hM.isMonotoneOver hY F)) := by
  refine ⟨hM.historyMap_realizes hY F, fun A hA => (below_causal_iff).mpr fun T w x => ?_⟩
  rw [lastOutput_historyMap]
  exact hA.lastOutput_le (historySup_isSup hM.overt Z) (historySup_isSup hM.overt Y)
    ((Admitted.submonad ρ σ).algebra_separated Z) w x

/-- **`E(A) ≤ F ⇔ A ≤ Hist F`**, for every causal `A` and every ambient `F`. -/
theorem eventual_le_iff (A : Causal X 𝒩 Z.A Y.A) (F : Z.A.carrier ⊗ X ⟶ Y.A.carrier) :
    (∀ ⦃T : C⦄ (d : T ⟶ Z.A.carrier) (x : T ⟶ X), Y.A.relates
      (lift d x ≫ eventual (historySup X hM.overt Y) A) (lift d x ≫ F)) ↔
        (histories X 𝒩 Y.A).relates A (historyMap F (hM.isMonotoneOver hY F)) :=
  InverseDiagram.eventual_le_iff A (historySup_isSup hM.overt Y)
    (fun _ _ _ x h => hM.lastOutput_monotone hY A h x) F _

/-- Monotonicity of the prefix maps on complete histories. -/
theorem output_sup_mono (A : Causal X 𝒩 Z.A Y.A) {φ ψ : T ⟶ Complete X 𝒩 Z.A}
    (hb : φ ≫ familiesBase ρ _ = ψ ≫ familiesBase ρ _)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Z.A.relates (term (e ≫ φ) i) (term (e ≫ ψ) i)) :
    Y.A.relates (φ ≫ onComplete A ≫ historySup X hM.overt Y)
      (ψ ≫ onComplete A ≫ historySup X hM.overt Y) := by
  have hs := historySup_isSup (X := X) hM.overt Y
  rw [← Category.assoc, ← Category.assoc]
  refine hs.sup_le _ _ fun S e n => ?_
  have h₁ := hs.term_le (e ≫ ψ ≫ onComplete A) n
  rw [← Category.assoc e, term_onComplete] at h₁ ⊢
  refine Y.A.trans (hM.lastOutput_monotone hY A (upTo_relates (φ := e ≫ φ) (ψ := e ≫ ψ)
    (fun V d i => by rw [← Category.assoc, ← Category.assoc]; exact h _ i) n) _) ?_
  rw [Category.assoc e φ, hb]
  rw [Category.assoc e ψ] at h₁
  simpa only [Category.assoc] using h₁

variable {K : OmegaCat ρ} (hK : 𝒩.IsFiniteData K) (φ : (Admitted.submonad ρ σ).obj K ≅ Z.A)
variable {b : 𝟙_ C ⟶ Z.A.carrier}
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ Z.A.carrier), Z.A.relates (toUnit T ≫ b) a)
include hK

/-- **The delay test extends from finite inputs to all inputs**: both sides are ambient maps of the
input, and every input is locally the supremum of an increasing sequence of finite inputs. -/
theorem delay_test_extends (A : Causal X 𝒩 Z.A Y.A)
    (h : ∀ ⦃T : C⦄ (k : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) (x : T ⟶ X),
      (lift (lift k (a ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow)) x ≫ delayed hb) ≫
          onComplete A ≫ historySup X hM.overt Y =
        lift (a ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) x ≫
          eventual (historySup X hM.overt Y) A)
    (k : T ⟶ 𝒩.N) (a : T ⟶ Z.A.carrier) (x : T ⟶ X) :
    (lift (lift k a) x ≫ delayed hb) ≫ onComplete A ≫ historySup X hM.overt Y =
      lift a x ≫ eventual (historySup X hM.overt Y) A := by
  obtain ⟨ν, hν⟩ := hK.enumerated
  let f₁ : Z.A.carrier ⊗ (𝒩.N ⊗ X) ⟶ Y.A.carrier :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ delayed hb ≫ onComplete A ≫
      historySup X hM.overt Y
  let f₂ : Z.A.carrier ⊗ (𝒩.N ⊗ X) ⟶ Y.A.carrier :=
    lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ eventual (historySup X hM.overt Y) A
  have e₁ : ∀ {S : C} (a : S ⟶ Z.A.carrier) (k : S ⟶ 𝒩.N) (x : S ⟶ X), lift a (lift k x) ≫ f₁ =
      (lift (lift k a) x ≫ delayed hb) ≫ onComplete A ≫ historySup X hM.overt Y := by
    intro S a k x
    simp only [f₁, comp_lift_assoc, comp_lift, lift_snd_assoc, lift_fst, lift_snd, Category.assoc]
  have e₂ : ∀ {S : C} (a : S ⟶ Z.A.carrier) (k : S ⟶ 𝒩.N) (x : S ⟶ X), lift a (lift k x) ≫ f₂ =
      lift a x ≫ eventual (historySup X hM.overt Y) A := by
    intro S a k x
    simp only [f₂, comp_lift_assoc, lift_snd_assoc, lift_fst, lift_snd]
  rw [← e₁ a k x, ← e₂ a k x]
  obtain ⟨S, q, hq, c, hc, -, hs⟩ := hM.exists_principal_chain ν hK.decidable
    (isDecidable_graph_of_order hK.separated hK.decidable) (a ≫ φ.inv.arrow)
  have := hq
  have hc' : 𝒩.IsIncreasing Z.A (c ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) := hc.map _
  have hs' : 𝒩.IsChainSup Z.A (c ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) (q ≫ a) := by
    have k := hs.iso φ
    have e : φ.inv.arrow ≫ φ.hom.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow φ.inv_hom_id
    rw [Category.assoc, Category.assoc, Category.assoc, e, Category.comp_id] at k
    exact k
  have r₁ := (hM.preserves_sup (isOmegaCpo_algebra hM.overt Z) hY f₁ hc' hs' (q ≫ lift k x)).2
  have r₂ := (hM.preserves_sup (isOmegaCpo_algebra hM.overt Z) hY f₂ hc' hs' (q ≫ lift k x)).2
  have e : lift (c ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) (snd _ _ ≫ q ≫ lift k x) ≫ f₁ =
      lift (c ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) (snd _ _ ≫ q ≫ lift k x) ≫ f₂ := by
    rw [comp_lift, comp_lift, e₁, e₂, h]
  rw [e] at r₁
  have r := r₁.unique ((Admitted.submonad ρ σ).algebra_separated Y) r₂
  have r' : (q ≫ lift a (lift k x)) ≫ f₁ = (q ≫ lift a (lift k x)) ≫ f₂ := by
    rw [comp_lift]
    exact r
  exact (cancel_epi q).mp ((Category.assoc _ _ _).symm.trans (r'.trans (Category.assoc _ _ _)))

/-- **Proposition 36.9, the delay criterion.** `A` realizes `E(A)` precisely when delaying the
disclosure of any finite input `a` by any finite number `k` of stages leaves its eventual output
unchanged: `s_Y(A(d_k(a))) = E(A)(a)`. -/
theorem realizes_eventual_iff (A : Causal X 𝒩 Z.A Y.A) :
    Realizes (historySup X hM.overt Z) (historySup X hM.overt Y) A
        (eventual (historySup X hM.overt Y) A) ↔
      ∀ ⦃T : C⦄ (k : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) (x : T ⟶ X),
        (lift (lift k (a ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow)) x ≫ delayed hb) ≫
            onComplete A ≫ historySup X hM.overt Y =
          lift (a ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) x ≫
            eventual (historySup X hM.overt Y) A := by
  have hsZ := historySup_isSup (X := X) hM.overt Z
  have hsY := historySup_isSup (X := X) hM.overt Y
  rw [realizes_iff_at]
  constructor
  · intro h T k a x
    have hd := isDelayed_delayed (X := X) hb k
      (a ≫ ((Admitted.submonad ρ σ).unit K ≫ φ.hom).arrow) x
    rw [h, hd.sup hsZ ((Admitted.submonad ρ σ).algebra_separated Z) hb, hd.base]
  · intro h T ψ
    refine (Admitted.submonad ρ σ).algebra_separated Y ?_ ?_
    · -- `s_Y(A(x)) ≤ E(A)(s_X(x))`
      rw [← Category.assoc]
      refine hsY.sup_le _ _ fun S e n => ?_
      rw [← Category.assoc e, term_onComplete]
      refine Y.A.trans (lastOutput_le_eventual A hsY
        (fun _ _ _ x h => hM.lastOutput_monotone hY A h x) _ _) ?_
      have k := hM.isMonotoneOver hY (eventual (historySup X hM.overt Y) A) _ _
        ((e ≫ ψ) ≫ familiesBase ρ _) (hsZ.term_le (e ≫ ψ) n)
      rw [← Category.assoc e (lift _ _), comp_lift,
        show lastOf (upTo (e ≫ ψ) n) = term (e ≫ ψ) n from rfl]
      simpa only [Category.assoc] using k
    · -- `E(A)(s_X(x))` is the supremum of the `E(A)(x_k) ≤ s_Y(A(d_k(x_k))) ≤ s_Y(A(x))`
      have k := (hM.preserves_sup (isOmegaCpo_algebra hM.overt Z) hY
        (eventual (historySup X hM.overt Y) A) (terms_increasing ψ)
        (hsZ ψ) (ψ ≫ familiesBase ρ _)).2
      have g := (k (𝟙 T) (ψ ≫ onComplete A ≫ historySup X hM.overt Y)).mpr fun S e n => ?_
      · rwa [Category.id_comp] at g
      · let x := (e ≫ ψ) ≫ familiesBase ρ _
        have hd := isDelayed_delayed (X := X) hb n (term (e ≫ ψ) n) x
        have l : lift n (e ≫ 𝟙 T) ≫ lift (InverseDiagram.terms ψ) (snd _ _ ≫ ψ ≫ familiesBase ρ _) ≫
            eventual (historySup X hM.overt Y) A =
              lift (term (e ≫ ψ) n) x ≫ eventual (historySup X hM.overt Y) A := by
          rw [← Category.assoc, comp_lift, Category.comp_id, terms_app, lift_snd_assoc,
            ← Category.assoc e]
        rw [l, ← hM.delay_test_extends hY hK φ hb A h n, ← Category.assoc e]
        refine hM.output_sup_mono hY A hd.base fun V d i => ?_
        have hd' := hd.comp d
        rw [comp_term] at hd'
        exact hd'.term_le _ hb i

end ModelPrinciples

end EffectiveDomainTheory
