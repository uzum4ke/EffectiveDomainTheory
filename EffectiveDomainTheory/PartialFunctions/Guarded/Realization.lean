import EffectiveDomainTheory.PartialFunctions.Guarded.Histories

/-!
# Causal maps and the maps they realize (Definition 36.7)

* **The supremum of a history** (`InverseDiagram.IsHistorySup`). A map `s : ΦHist D → D` takes every
  complete history to the supremum of its terms. For an algebra `K` of `JΣ` it is
  `s_K(x) = x^#(τ)`, the structure map at the ideal `{z | ∃ n. z ≤ xₙ}`
  (`InverseDiagram.historySup`), and for a dcpo the same formula holds with all ideals
  (`InverseDiagram.dcpoHistorySup`). The constant histories give a section
  (`InverseDiagram.constantHistory_sup`).
* **Realization** (`InverseDiagram.Realizes`): the square `s_E ∘ ΦA = F ∘ s_D`, with parameters.
* **Recovering `F`** (`InverseDiagram.realizes_iff`, `InverseDiagram.exists_realizes_iff`):
  `s_E ∘ ΦA` factors through `s_D` exactly when it equalizes the kernel pair of `s_D`, and then
  `F(a) = s_E(A(ā))`.
* **A consequence of causality** (`InverseDiagram.Realizes.term_le`): `A(x)_n ≤ F(x_n)`. Hence `F`
  is monotone (`InverseDiagram.Realizes.monotone`) and preserves the suprema of increasing
  sequences (`InverseDiagram.Realizes.preserves_sup`).
* **The entrywise map** `Hist F` realizes every monotone `F` which preserves these suprema
  (`InverseDiagram.historyMap_realizes`). In particular `Hist f` realizes `f` for a morphism `f` of
  algebras of `JΣ` (`InverseDiagram.historyMap_realizes_algebra`) and for a Scott map of dcpos
  (`InverseDiagram.historyMap_realizes_dcpo`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D E K : OmegaCat ρ}

namespace InverseDiagram

/-! ## Suprema of complete histories -/

/-- `s : ΦHist D → D` takes each complete history to the supremum of its terms. -/
def IsHistorySup (s : Complete X 𝒩 D ⟶ D.carrier) : Prop :=
  ∀ ⦃T : C⦄ (φ : T ⟶ Complete X 𝒩 D), 𝒩.IsChainSup D (terms φ) (φ ≫ s)

theorem terms_comp (φ : T ⟶ Complete X 𝒩 D) (e : S ⟶ T) :
    terms (e ≫ φ) = 𝒩.N ◁ e ≫ terms φ := by
  rw [terms, terms, comp_term, whiskerLeft_snd_assoc, whiskerLeft_fst]

/-- It is enough to have the supremum of the generic history. -/
theorem isHistorySup_iff (s : Complete X 𝒩 D ⟶ D.carrier) :
    IsHistorySup s ↔ 𝒩.IsChainSup D (terms (𝟙 (Complete X 𝒩 D))) s := by
  constructor
  · intro h
    have k := h (𝟙 _)
    rwa [Category.id_comp] at k
  · intro h T φ
    have k := h.substitute φ
    rwa [← terms_comp, Category.comp_id] at k

variable (X) in
/-- **`s_K(x) = x^#(τ)`** for an algebra `K` of `JΣ`: the structure map at the admitted ideal
`{z | ∃ n. z ≤ xₙ}`. -/
def historySup (hN : Overt ρ σ 𝒩.N) (K : (Admitted.submonad ρ σ).Algebra) :
    Complete X 𝒩 K.A ⟶ K.A.carrier := algebraSup hN (terms_increasing (𝟙 _))

theorem historySup_isSup (hN : Overt ρ σ 𝒩.N) (K : (Admitted.submonad ρ σ).Algebra) :
    IsHistorySup (historySup X hN K) :=
  (isHistorySup_iff _).mpr (algebraSup_isChainSup hN _)

variable (X 𝒩) in
/-- The supremum of a history in a dcpo. -/
def dcpoHistorySup (K : Ideal.Algebra ρ) : Complete X 𝒩 K.A ⟶ K.A.carrier :=
  dcpoSup (terms_increasing (𝟙 _))

theorem dcpoHistorySup_isSup (K : Ideal.Algebra ρ) : IsHistorySup (dcpoHistorySup X 𝒩 K) :=
  (isHistorySup_iff _).mpr (dcpoSup_isChainSup _)

variable (X 𝒩 D) in
/-- **The constant histories** `(a, x) ↦ ā`. -/
def constantHistory : D.carrier ⊗ X ⟶ Complete X 𝒩 D :=
  (exists_constant (𝒩 := 𝒩) (fst D.carrier X) (snd D.carrier X)).choose

theorem constantHistory_base (d : T ⟶ D.carrier) (x : T ⟶ X) :
    (lift d x ≫ constantHistory X 𝒩 D) ≫ familiesBase ρ _ = x := by
  have k := (exists_constant (𝒩 := 𝒩) (fst D.carrier X) (snd D.carrier X)).choose_spec.1
  rw [Category.assoc, constantHistory, k, lift_snd]

theorem constantHistory_term (d : T ⟶ D.carrier) (x : T ⟶ X) (n : T ⟶ 𝒩.N) :
    term (lift d x ≫ constantHistory X 𝒩 D) n = d := by
  have k := (exists_constant (𝒩 := 𝒩) (fst D.carrier X) (snd D.carrier X)).choose_spec.2
    (lift d x) n
  rwa [lift_fst] at k

/-- The supremum is determined by the terms. -/
theorem IsHistorySup.eq_of_le {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (φ : T ⟶ Complete X 𝒩 D) {d : T ⟶ D.carrier} (sep : D.IsSeparated)
    (h : 𝒩.IsChainSup D (terms φ) d) : φ ≫ s = d := (hs φ).unique sep h

theorem IsHistorySup.term_le {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) : D.relates (term φ n) (φ ≫ s) := by
  have k := (hs φ).le n (𝟙 T)
  rwa [terms_app, Category.id_comp, Category.id_comp] at k

theorem IsHistorySup.sup_le {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (φ : T ⟶ Complete X 𝒩 D) (z : T ⟶ D.carrier)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), D.relates (term (e ≫ φ) n) (e ≫ z)) :
    D.relates (φ ≫ s) z := by
  have k := (hs φ (𝟙 T) z).mpr fun S e n => by
    rw [Category.comp_id, terms_app]
    exact h e n
  rwa [Category.id_comp] at k

/-- A history which reaches a value `d` and stays below it has supremum `d`. -/
theorem IsHistorySup.eq_of_term {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (sep : D.IsSeparated) (φ : T ⟶ Complete X 𝒩 D) (d : T ⟶ D.carrier) (n : T ⟶ 𝒩.N)
    (hn : D.relates d (term φ n))
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), D.relates (term (e ≫ φ) n) (e ≫ d)) :
    φ ≫ s = d := sep (hs.sup_le φ d h) (D.trans hn (hs.term_le φ n))

/-- **The constant histories are a section** of `s`. -/
theorem constantHistory_sup {s : Complete X 𝒩 D ⟶ D.carrier} (hs : IsHistorySup s)
    (sep : D.IsSeparated) (d : T ⟶ D.carrier) (x : T ⟶ X) :
    lift d x ≫ constantHistory X 𝒩 D ≫ s = d := by
  rw [← Category.assoc]
  refine hs.eq_of_term sep _ d (𝒩.zeroAt T) ?_ fun S e n => ?_
  · rw [constantHistory_term]
    exact D.refl _
  · rw [← Category.assoc, comp_lift, constantHistory_term]
    exact D.refl _

/-! ## Realization -/

section Realizes

variable (s : Complete X 𝒩 D ⟶ D.carrier) (t : Complete X 𝒩 E ⟶ E.carrier)

/-- **`A` realizes `F`** (Definition 36.7): the square `s_E ∘ ΦA = F ∘ s_D` commutes. Over `X` both
are families with parameters in `X`. -/
def Realizes (A : Causal X 𝒩 D E) (F : D.carrier ⊗ X ⟶ E.carrier) : Prop :=
  onComplete A ≫ t = lift s (familiesBase ρ _) ≫ F

variable {s t} {A : Causal X 𝒩 D E} {F : D.carrier ⊗ X ⟶ E.carrier}

/-- The square at generalized elements. -/
theorem realizes_iff_at : Realizes s t A F ↔ ∀ ⦃T : C⦄ (φ : T ⟶ Complete X 𝒩 D),
    φ ≫ onComplete A ≫ t = lift (φ ≫ s) (φ ≫ familiesBase ρ _) ≫ F := by
  constructor
  · intro h T φ
    rw [show onComplete A ≫ t = _ from h, ← Category.assoc, comp_lift]
  · intro h
    have k := h (𝟙 _)
    rwa [Category.id_comp, Category.id_comp, Category.id_comp] at k

variable (hs : IsHistorySup s) (ht : IsHistorySup t) (hD : D.IsSeparated)

include hs hD in
/-- **The map realized by `A` is recovered from `A`**: `F(a) = s_E(A(ā))`. -/
theorem Realizes.eq (h : Realizes s t A F) :
    F = constantHistory X 𝒩 D ≫ onComplete A ≫ t := by
  have k := realizes_iff_at.mp h (constantHistory X 𝒩 D)
  have e : constantHistory X 𝒩 D = lift (fst D.carrier X) (snd D.carrier X) ≫
      constantHistory X 𝒩 D := by rw [lift_fst_snd, Category.id_comp]
  have k₁ : constantHistory X 𝒩 D ≫ s = fst _ _ := by
    rw [e, Category.assoc]
    exact constantHistory_sup hs hD _ _
  have k₂ : constantHistory X 𝒩 D ≫ familiesBase ρ _ = snd _ _ := by
    rw [e]
    exact constantHistory_base _ _
  rw [k, k₁, k₂, lift_fst_snd, Category.id_comp]

include hs hD in
/-- **`s_E ∘ ΦA` factors through `s_D` exactly when it equalizes the kernel pair of `s_D`**, and the
factor is `a ↦ s_E(A(ā))`. Over `X` the kernel pair is taken for a fixed parameter. -/
theorem realizes_iff : Realizes s t A (constantHistory X 𝒩 D ≫ onComplete A ≫ t) ↔
    ∀ ⦃T : C⦄ (φ ψ : T ⟶ Complete X 𝒩 D), φ ≫ familiesBase ρ _ = ψ ≫ familiesBase ρ _ →
      φ ≫ s = ψ ≫ s → φ ≫ onComplete A ≫ t = ψ ≫ onComplete A ≫ t := by
  rw [realizes_iff_at]
  constructor
  · intro h T φ ψ hb hφ
    rw [h φ, h ψ, hb, hφ]
  · intro h T φ
    refine (h φ (lift (φ ≫ s) (φ ≫ familiesBase ρ _) ≫ constantHistory X 𝒩 D) ?_ ?_).trans
      (Category.assoc _ _ _)
    · rw [constantHistory_base]
    · rw [Category.assoc, constantHistory_sup hs hD]

include hs hD in
/-- A causal map realizes some family of maps exactly when `s_E ∘ ΦA` equalizes the kernel pair, and
at most one. -/
theorem exists_realizes_iff : (∃! F : D.carrier ⊗ X ⟶ E.carrier, Realizes s t A F) ↔
    ∀ ⦃T : C⦄ (φ ψ : T ⟶ Complete X 𝒩 D), φ ≫ familiesBase ρ _ = ψ ≫ familiesBase ρ _ →
      φ ≫ s = ψ ≫ s → φ ≫ onComplete A ≫ t = ψ ≫ onComplete A ≫ t := by
  rw [← realizes_iff hs hD]
  constructor
  · rintro ⟨F, hF, -⟩
    have hF : Realizes s t A F := hF
    rwa [← hF.eq hs hD]
  · exact fun h => ⟨_, h, fun F hF => hF.eq hs hD⟩

/-! ### A consequence of causality -/

include hs ht hD in
/-- **`A(x)_n ≤ F(x_n)`** when `A` realizes `F`. -/
theorem Realizes.lastOutput_le (h : Realizes s t A F) (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    E.relates (lastOutput A w x) (lift (lastOf w) x ≫ F) := by
  obtain ⟨φ, hb, hw, hφ⟩ := exists_repeat w x
  have k := ht.term_le (φ ≫ onComplete A) (w ≫ 𝒩.len D)
  have hsw : φ ≫ s = lastOf w := by
    refine hs.eq_of_term hD φ (lastOf w) (w ≫ 𝒩.len D) ?_ fun S e n => ?_
    · have k := hφ (𝟙 T) (w ≫ 𝒩.len D)
      rw [Category.id_comp, Category.id_comp] at k
      rw [k]
      exact D.refl _
    · rw [hφ, comp_lastOf]
      exact entry_le_last _ _
  rwa [term_onComplete, hw, hb, Category.assoc, realizes_iff_at.mp h φ, hb, hsw] at k

include hs ht hD in
theorem Realizes.term_le (h : Realizes s t A F) (φ : T ⟶ Complete X 𝒩 D) (n : T ⟶ 𝒩.N) :
    E.relates (term (φ ≫ onComplete A) n)
      (lift (term φ n) (φ ≫ familiesBase ρ _) ≫ F) := by
  rw [term_onComplete]
  exact h.lastOutput_le hs ht hD _ _

/-- The history which is `a` up to `n` and `b` afterwards, for `a ≤ b`. -/
theorem exists_step (n : T ⟶ 𝒩.N) {a b : T ⟶ D.carrier} (hab : D.relates a b) (x : T ⟶ X) :
    ∃ φ : T ⟶ Complete X 𝒩 D, φ ≫ familiesBase ρ _ = x ∧
      (∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ n)) →
        term (e ≫ φ) i = e ≫ a) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift (e ≫ n) i) →
        term (e ≫ φ) i = e ≫ b := by
  have hP : Truth.IsDecidable ρ (pull (lift (fst 𝒩.N T) (snd _ _ ≫ n)) 𝒩.le) :=
    (𝒩.isDecidable_le ρ).pull _
  let c : 𝒩.N ⊗ T ⟶ D.carrier := Truth.cond hP (snd _ _ ≫ a) (snd _ _ ≫ b)
  have h₁ : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ n)) →
      lift i e ≫ c = e ≫ a := by
    intro S e i hi
    rw [Truth.cond_pos _ _ _ ((holds_pull _ _ _).mpr (by
      rwa [comp_lift, lift_snd_assoc, lift_fst])), lift_snd_assoc]
  have h₂ : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift (e ≫ n) i) →
      lift i e ≫ c = e ≫ b := by
    intro S e i hi
    rw [Truth.cond_neg _ _ _ ((Truth.holds_neg _ _).mpr fun V d hd => by
      rw [holds_pull, comp_lift d, comp_lift, lift_snd_assoc, lift_fst] at hd
      have k := holds_precomp hi d
      rw [comp_lift, ← Category.assoc] at k
      exact 𝒩.degenerate_of_lt_le ρ k hd), lift_snd_assoc]
  have hc : 𝒩.IsIncreasing D c := fun S i e => by
    refine 𝒩.relates_of_le_cases D i (e ≫ n) (fun V d hd => ?_) fun V d hd => ?_
    · rw [← Category.assoc, comp_lift, h₁ _ _ (by rwa [Category.assoc]), ← Category.assoc,
        comp_lift]
      refine 𝒩.relates_of_le_cases D (d ≫ i ≫ 𝒩.succ) ((d ≫ e) ≫ n) (fun W g hg => ?_)
        fun W g hg => ?_
      · rw [← Category.assoc g (lift _ _), comp_lift, h₁ _ _ (by rwa [Category.assoc g])]
        simp only [Category.assoc]
        exact D.refl _
      · have k := D.reindex (g ≫ d ≫ e) hab
        rw [← Category.assoc g (lift _ _), comp_lift, h₂ _ _ (by rwa [Category.assoc g])]
        simp only [Category.assoc] at k ⊢
        exact k
    · have hd' : 𝒩.lt.Factors (lift ((d ≫ e) ≫ n) (d ≫ i)) := by rwa [Category.assoc]
      rw [← Category.assoc, comp_lift, h₂ _ _ hd', ← Category.assoc, comp_lift, h₂ _ _ (by
        rw [← Category.assoc]
        exact 𝒩.lt_trans hd' (𝒩.lt_succ_self _))]
      exact D.refl _
  obtain ⟨φ, hb, ht⟩ := exists_history hc x
  refine ⟨φ, hb, fun S e i hi => ?_, fun S e i hi => ?_⟩
  · rw [← terms_app, ht, h₁ e i hi]
  · rw [← terms_app, ht, h₂ e i hi]

include hs ht hD in
/-- **Every realized family is monotone.** -/
theorem Realizes.monotone (h : Realizes s t A F) {a b : T ⟶ D.carrier} (hab : D.relates a b)
    (x : T ⟶ X) : E.relates (lift a x ≫ F) (lift b x ≫ F) := by
  obtain ⟨φ, hφb, hφ⟩ := exists_constant (𝒩 := 𝒩) (D := D) a x
  have hsφ : φ ≫ s = a := hs.eq_of_term hD φ a (𝒩.zeroAt T)
    (by have k := hφ (𝟙 T) (𝒩.zeroAt T)
        rw [Category.id_comp, Category.id_comp] at k
        rw [k]; exact D.refl _)
    (fun S e n => by rw [hφ]; exact D.refl _)
  have k := realizes_iff_at.mp h φ
  rw [hsφ, hφb, ← Category.assoc] at k
  rw [← k]
  refine ht.sup_le _ _ fun S e n => ?_
  obtain ⟨ψ, hψb, hψ₁, hψ₂⟩ := exists_step (X := X) n (D.reindex e hab) (e ≫ x)
  have hsψ : ψ ≫ s = e ≫ b := hs.eq_of_term hD ψ (e ≫ b) (n ≫ 𝒩.succ)
    (by have k := hψ₂ (𝟙 S) (n ≫ 𝒩.succ) (by rw [Category.id_comp]; exact 𝒩.lt_succ_self n)
        rw [Category.id_comp, Category.id_comp] at k
        rw [k]; exact D.refl _)
    (fun V d m => 𝒩.relates_of_le_cases D m (d ≫ n) (fun W g hg => by
      have k := D.reindex (g ≫ d) (D.reindex e hab)
      rw [comp_term, ← Category.assoc g d ψ, hψ₁ _ _ (by rwa [Category.assoc])]
      simp only [Category.assoc] at k ⊢
      exact k) (fun W g hg => by
      rw [comp_term, ← Category.assoc g d ψ, hψ₂ _ _ (by rwa [Category.assoc]), Category.assoc]
      exact D.refl _))
  have hu : upTo (e ≫ φ) n = upTo ψ n := prefix_ext (by rw [upTo_len, upTo_len])
    fun V d i hi => by
      rw [upTo_len] at hi
      rw [comp_upTo, comp_upTo, entry_upTo _ hi, entry_upTo _ hi, ← Category.assoc, hφ,
        hψ₁ d i hi, Category.assoc]
  have k₂ := ht.term_le (ψ ≫ onComplete A) n
  rw [Category.assoc, realizes_iff_at.mp h ψ, hψb, hsψ, term_onComplete, hψb, ← hu] at k₂
  rw [← Category.assoc e φ, term_onComplete, Category.assoc e φ, hφb, ← Category.assoc e (lift b x),
    comp_lift]
  exact k₂

include hs ht hD in
/-- **Every realized family preserves the suprema of increasing sequences.** -/
theorem Realizes.preserves_sup (h : Realizes s t A F) {a : 𝒩.N ⊗ T ⟶ D.carrier}
    (ha : 𝒩.IsIncreasing D a) {d : T ⟶ D.carrier} (hd : 𝒩.IsChainSup D a d) (x : T ⟶ X) :
    𝒩.IsChainSup E (lift a (snd _ _ ≫ x) ≫ F) (lift d x ≫ F) := by
  obtain ⟨φ, hφb, hφ⟩ := exists_history ha x
  have hsφ : φ ≫ s = d := hs.eq_of_le φ hD (by rwa [hφ])
  have hF : φ ≫ onComplete A ≫ t = lift d x ≫ F := by
    rw [realizes_iff_at.mp h φ, hsφ, hφb]
  intro S e z
  constructor
  · intro k V g n
    refine E.trans ?_ (E.reindex g k)
    rw [← Category.assoc, comp_lift, lift_snd_assoc, ← Category.assoc, ← Category.assoc,
      comp_lift, Category.assoc g e d, Category.assoc g e x, ← Category.assoc g e d,
      ← Category.assoc g e x]
    refine h.monotone hs ht hD ?_ _
    exact hd.le n (g ≫ e)
  · intro k
    rw [← hF, ← Category.assoc, ← Category.assoc]
    refine ht.sup_le _ _ fun V g n => ?_
    refine E.trans ?_ (k g n)
    rw [← Category.assoc, ← Category.assoc]
    refine E.trans (h.term_le hs ht hD ((g ≫ e) ≫ φ) n) ?_
    rw [← terms_app, hφ, Category.assoc (g ≫ e), hφb, ← Category.assoc (lift n (g ≫ e)),
      comp_lift, lift_snd_assoc]
    exact E.refl _

/-! ### The entrywise map -/

theorem terms_historyMap (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F)
    (φ : T ⟶ Complete X 𝒩 D) : terms (φ ≫ onComplete (historyMap F hF)) =
      lift (terms φ) (snd _ _ ≫ φ ≫ familiesBase ρ _) ≫ F := by
  rw [terms, ← Category.assoc, term_historyMap, terms, Category.assoc]

include hs ht in
/-- **`Hist F` realizes `F`** when `F` is monotone and preserves suprema of increasing sequences. -/
theorem historyMap_realizes (hE : E.IsSeparated) (F : D.carrier ⊗ X ⟶ E.carrier)
    (hF : IsMonotoneOver F)
    (h : ∀ ⦃T : C⦄ (a : 𝒩.N ⊗ T ⟶ D.carrier) (d : T ⟶ D.carrier) (x : T ⟶ X),
      𝒩.IsIncreasing D a → 𝒩.IsChainSup D a d →
        𝒩.IsChainSup E (lift a (snd _ _ ≫ x) ≫ F) (lift d x ≫ F)) :
    Realizes s t (historyMap F hF) F :=
  realizes_iff_at.mpr fun T φ => by
    rw [← Category.assoc]
    refine (ht (φ ≫ onComplete (historyMap F hF))).unique hE ?_
    rw [terms_historyMap]
    exact h _ _ _ (terms_increasing φ) (hs φ)

omit [MonoidalClosed C] in
/-- A monotone map, constant in the parameter. -/
theorem isMonotoneOver_fst (f : D ⟶ E) : IsMonotoneOver (fst D.carrier X ≫ f.arrow) :=
  fun T d d' x h => by
    rw [lift_fst_assoc, lift_fst_assoc]
    exact f.map_rel h

variable (X) in
/-- **`Hist f` realizes `f`** for every morphism `f` of algebras of `JΣ`. -/
theorem historyMap_realizes_algebra (hN : Overt ρ σ 𝒩.N) {K L : (Admitted.submonad ρ σ).Algebra}
    (f : K ⟶ L) : Realizes (historySup X hN K) (historySup X hN L)
      (historyMap (fst _ _ ≫ f.f.arrow) (isMonotoneOver_fst f.f)) (fst _ _ ≫ f.f.arrow) :=
  historyMap_realizes (historySup_isSup hN K) (historySup_isSup hN L)
    ((Admitted.submonad ρ σ).algebra_separated L) _ _ fun T a d x ha hd => by
      rw [lift_fst_assoc, lift_fst_assoc,
        hd.unique ((Admitted.submonad ρ σ).algebra_separated K) (algebraSup_isChainSup hN ha),
        algebraSup_map]
      exact algebraSup_isChainSup hN _

variable (X) in
/-- `Hist f` realizes `f` for every Scott map `f` of dcpos. -/
theorem historyMap_realizes_dcpo {K L : Ideal.Algebra ρ} (f : K ⟶ L) :
    Realizes (dcpoHistorySup X 𝒩 K) (dcpoHistorySup X 𝒩 L)
      (historyMap (fst _ _ ≫ f.f.arrow) (isMonotoneOver_fst f.f)) (fst _ _ ≫ f.f.arrow) :=
  historyMap_realizes (dcpoHistorySup_isSup K) (dcpoHistorySup_isSup L)
    (Ideal.algebra_separated L) _ _ fun T a d x ha hd => by
      rw [lift_fst_assoc, lift_fst_assoc,
        hd.unique (Ideal.algebra_separated K) (dcpoSup_isChainSup ha), dcpoSup_map]
      exact dcpoSup_isChainSup _

end Realizes

end InverseDiagram

end EffectiveDomainTheory
