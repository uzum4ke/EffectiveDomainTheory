import EffectiveDomainTheory.PartialFunctions.Guarded.Realization

/-!
# Histories of a product (§36.5)

* `InverseDiagram.exists_into`, `InverseDiagram.into_ext`: a map `A → Hist E` of diagrams is the
  same as a map from the elements of `A` to `E` which increases under restriction, by its last
  entries.
* `InverseDiagram.historyProductIso`: **histories of a product are pairs of histories**,
  `Hist(D × E) ≅ Hist D × Hist E`.
* `InverseDiagram.productSup`: the supremum of a history of pairs is the pair of the suprema
  (`InverseDiagram.isHistorySup_productSup`); for algebras of `JΣ` this is the supremum of the
  product algebra (`InverseDiagram.historySup_product`).
* `InverseDiagram.RealizesPair`: a causal map `A : Hist D × Hist E → Hist K` realizes
  `F : D × E → K`.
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
variable {S T Z : C} {𝒩 : NumeralObject C} {D E K : OmegaCat ρ}

namespace InverseDiagram

/-! ## Maps into histories -/

section Into

variable {A : InverseDiagram 𝒩 Z}

/-- The last entry of the value of a map `A → Hist E`. -/
abbrev lastValue (g : A ⟶ historyDiagram Z 𝒩 E) (a : T ⟶ A.total) : T ⟶ E.carrier :=
  lastOf (prefixOf (a ≫ g.arrow))

theorem comp_lastValue (g : A ⟶ historyDiagram Z 𝒩 E) (e : S ⟶ T) (a : T ⟶ A.total) :
    e ≫ lastValue g a = lastValue g (e ≫ a) := by
  rw [lastValue, comp_lastOf, comp_prefixOf, ← Category.assoc]

theorem entry_value (g : A ⟶ historyDiagram Z 𝒩 E) {a a' : T ⟶ A.total} {m : T ⟶ 𝒩.N}
    (h : A.Res a m a') : entry (prefixOf (a ≫ g.arrow)) m = lastValue g a' :=
  ((history_res _ _ _).mp (g.natural h)).1.last.symm

theorem value_len (g : A ⟶ historyDiagram Z 𝒩 E) (a : T ⟶ A.total) :
    prefixOf (a ≫ g.arrow) ≫ 𝒩.len E = a ≫ A.stage := by
  rw [prefixOf_len, stage_comp]

theorem lastValue_comp {B : InverseDiagram 𝒩 Z} (f : B ⟶ A) (g : A ⟶ historyDiagram Z 𝒩 E)
    (b : T ⟶ B.total) : lastValue (f ≫ g) b = lastValue g (b ≫ f.arrow) := by
  rw [lastValue, comp_arrow, ← Category.assoc]

/-- The last value of a composite with a causal map. -/
theorem lastValue_causal (g : A ⟶ historyDiagram Z 𝒩 D) (B : Causal Z 𝒩 D E) (a : T ⟶ A.total) :
    lastValue (g ≫ B) a = lastOutput B (prefixOf (a ≫ g.arrow)) (a ≫ A.base) := by
  have k := atPrefix_eta (a ≫ g.arrow)
  rw [base_comp] at k
  rw [lastOutput, outputs, k, lastValue_comp]

/-- **A map into histories is determined by its last entries.** -/
theorem into_ext {g g' : A ⟶ historyDiagram Z 𝒩 E}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ A.total), lastValue g a = lastValue g' a) : g = g' := by
  apply hom_ext
  rw [← Category.id_comp g.arrow, ← Category.id_comp g'.arrow, ← atPrefix_eta (𝟙 _ ≫ g.arrow),
    ← atPrefix_eta (𝟙 _ ≫ g'.arrow), base_comp, base_comp]
  congr 1
  refine prefix_ext (by rw [value_len, value_len]) fun S e i hi => ?_
  rw [value_len] at hi
  obtain ⟨b, hb⟩ := exists_res (A := A) (a := e ≫ 𝟙 _) (m := i) (by rwa [Category.assoc])
  rw [comp_prefixOf, comp_prefixOf, ← Category.assoc, ← Category.assoc, entry_value g hb,
    entry_value g' hb, h]

/-- **A map into histories from its last entries**: a map from the elements of `A` which increases
under restriction. -/
theorem exists_into (f : A.total ⟶ E.carrier)
    (hf : ∀ ⦃T : C⦄ (a a' : T ⟶ A.total) (m : T ⟶ 𝒩.N), A.Res a m a' →
      E.relates (a' ≫ f) (a ≫ f)) :
    ∃ g : A ⟶ historyDiagram Z 𝒩 E, ∀ ⦃T : C⦄ (a : T ⟶ A.total), lastValue g a = a ≫ f := by
  obtain ⟨c, hc⟩ := exists_res (A := A) (a := snd 𝒩.N A.total)
    (m := lift (fst _ _) (snd _ _ ≫ A.stage) ≫ 𝒩.min ρ) (𝒩.min_le_right ρ _ _)
  have hc' : ∀ {S : C} (e : S ⟶ A.total) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ A.stage)) →
      A.Res e i (lift i e ≫ c) := fun e i hi => by
    have k := hc.comp (lift i e)
    rwa [lift_snd, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, 𝒩.min_of_le ρ hi] at k
  obtain ⟨v, hl, he⟩ := exists_prefix (D := E) A.stage (c ≫ f) fun S e i j hij hj => by
    rw [← Category.assoc, ← Category.assoc]
    exact hf _ _ i ((hc' e j hj).through hij (hc' e i (𝒩.le_trans hij hj)))
  have hv : ∀ {S : C} (e a : S ⟶ A.total) (i : S ⟶ 𝒩.N), A.Res e i a →
      entry (e ≫ v) i = a ≫ f := fun e a i h => by
    rw [he e i h.le, ← Category.assoc, (hc' e i h.le).unique h]
  let g : A ⟶ historyDiagram Z 𝒩 E :=
    { arrow := atPrefix v A.base
      stage := by rw [atPrefix_stage, hl]
      base := atPrefix_base _ _
      natural := fun T a b m h => by
        rw [comp_atPrefix, comp_atPrefix, h.base]
        refine res_atPrefix ⟨?_, ?_, fun S e i hi => ?_⟩ _
        · rw [Category.assoc, hl]
          exact h.le
        · rw [Category.assoc, hl, h.stage]
        · have h' := h.comp e
          obtain ⟨w, hw⟩ := exists_res (𝒩.le_trans hi h'.le)
          rw [← Category.assoc, ← Category.assoc, hv _ w i hw, hv _ w i (h'.through hi hw)] }
  refine ⟨g, fun T a => ?_⟩
  have e : prefixOf (a ≫ g.arrow) = a ≫ v := by
    change prefixOf (a ≫ atPrefix v A.base) = _
    rw [comp_atPrefix, prefixOf_atPrefix]
  rw [lastValue, lastOf, value_len, e]
  exact hv a a _ (Res.refl a)

end Into

/-! ## Histories of a product -/

variable (Z 𝒩 D E) in
/-- The first coordinate `Hist(D × E) → Hist D`. -/
def firstHistory : Causal Z 𝒩 (D.product E) D :=
  historyMap (fst (D.product E).carrier Z ≫ (D.first E).arrow) (isMonotoneOver_fst _)

variable (Z 𝒩 D E) in
/-- The second coordinate `Hist(D × E) → Hist E`. -/
def secondHistory : Causal Z 𝒩 (D.product E) E :=
  historyMap (fst (D.product E).carrier Z ≫ (D.second E).arrow) (isMonotoneOver_fst _)

theorem lastOutput_firstHistory (w : T ⟶ 𝒩.Prefix (D.product E)) (z : T ⟶ Z) :
    lastOutput (firstHistory Z 𝒩 D E) w z = lastOf w ≫ fst D.carrier E.carrier := by
  rw [firstHistory, lastOutput_historyMap, lift_fst_assoc]
  rfl

theorem lastOutput_secondHistory (w : T ⟶ 𝒩.Prefix (D.product E)) (z : T ⟶ Z) :
    lastOutput (secondHistory Z 𝒩 D E) w z = lastOf w ≫ snd D.carrier E.carrier := by
  rw [secondHistory, lastOutput_historyMap, lift_fst_assoc]
  rfl

private theorem exists_pairHistory :
    ∃ g : historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E ⟶ historyDiagram Z 𝒩 (D.product E),
      ∀ ⦃T : C⦄ (a : T ⟶ (historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E).total),
        lastValue g a = lift (lastValue (fst (historyDiagram Z 𝒩 D) (historyDiagram Z 𝒩 E)) a)
          (lastValue (snd (historyDiagram Z 𝒩 D) (historyDiagram Z 𝒩 E)) a) := by
  let A := historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E
  let p : A ⟶ historyDiagram Z 𝒩 D := fst _ _
  let q : A ⟶ historyDiagram Z 𝒩 E := snd _ _
  have hv : ∀ {T : C} (a : T ⟶ A.total),
      a ≫ lift (lastValue p (𝟙 _)) (lastValue q (𝟙 _)) = lift (lastValue p a) (lastValue q a) :=
    fun a => by rw [comp_lift, comp_lastValue, comp_lastValue, Category.comp_id]
  obtain ⟨g, hg⟩ := exists_into (A := A) (E := D.product E)
    (lift (lastValue p (𝟙 _)) (lastValue q (𝟙 _))) fun T a a' m h => by
      rw [hv, hv]
      refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
      · rw [lift_fst, lift_fst, ← entry_value p h]
        exact entry_le_last _ _
      · rw [lift_snd, lift_snd, ← entry_value q h]
        exact entry_le_last _ _
  exact ⟨g, fun T a => (hg a).trans (hv a)⟩

variable (Z 𝒩 D E) in
/-- The history of pairs `(x₀, y₀), (x₁, y₁), …`. -/
def pairHistory :
    historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E ⟶ historyDiagram Z 𝒩 (D.product E) :=
  exists_pairHistory.choose

theorem lastValue_pairHistory (a : T ⟶ (historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E).total) :
    lastValue (pairHistory Z 𝒩 D E) a =
      lift (lastValue (fst (historyDiagram Z 𝒩 D) (historyDiagram Z 𝒩 E)) a)
        (lastValue (snd (historyDiagram Z 𝒩 D) (historyDiagram Z 𝒩 E)) a) :=
  exists_pairHistory.choose_spec a

theorem pairHistory_first : pairHistory Z 𝒩 D E ≫ firstHistory Z 𝒩 D E = fst _ _ :=
  into_ext fun T a => by
    rw [lastValue_causal, lastOutput_firstHistory]
    refine (congrArg (· ≫ fst D.carrier E.carrier) (lastValue_pairHistory a)).trans ?_
    exact lift_fst _ _

theorem pairHistory_second : pairHistory Z 𝒩 D E ≫ secondHistory Z 𝒩 D E = snd _ _ :=
  into_ext fun T a => by
    rw [lastValue_causal, lastOutput_secondHistory]
    refine (congrArg (· ≫ snd D.carrier E.carrier) (lastValue_pairHistory a)).trans ?_
    exact lift_snd _ _

variable (Z 𝒩 D E) in
/-- **Histories of a product are pairs of histories**, `Hist(D × E) ≅ Hist D × Hist E`. -/
def historyProductIso : historyDiagram Z 𝒩 (D.product E) ≅
    historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E where
  hom := lift (firstHistory Z 𝒩 D E) (secondHistory Z 𝒩 D E)
  inv := pairHistory Z 𝒩 D E
  hom_inv_id := into_ext fun T a => by
    rw [lastValue_comp, lastValue_pairHistory, ← lastValue_comp, ← lastValue_comp, lift_fst,
      lift_snd]
    have h₁ := lastValue_causal (𝟙 _) (firstHistory Z 𝒩 D E) a
    have h₂ := lastValue_causal (𝟙 _) (secondHistory Z 𝒩 D E) a
    rw [lastOutput_firstHistory, Category.id_comp] at h₁
    rw [lastOutput_secondHistory, Category.id_comp] at h₂
    rw [h₁, h₂, ← comp_lift, lift_fst_snd]
    exact Category.comp_id _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, pairHistory_first, Category.id_comp]
    · rw [Category.assoc, lift_snd, pairHistory_second, Category.id_comp]

/-- The last value of a pair of maps into histories. -/
theorem lastValue_lift_pair {A : InverseDiagram 𝒩 Z} (f : A ⟶ historyDiagram Z 𝒩 D)
    (g : A ⟶ historyDiagram Z 𝒩 E) (a : T ⟶ A.total) :
    lastValue (lift f g ≫ (historyProductIso Z 𝒩 D E).inv) a =
      lift (lastValue f a) (lastValue g a) := by
  rw [lastValue_comp]
  refine (lastValue_pairHistory _).trans ?_
  rw [← lastValue_comp, ← lastValue_comp, lift_fst, lift_snd]

/-- The terms of a causal map into histories of pairs. -/
theorem term_lift_pair (f : Causal Z 𝒩 K D) (g : Causal Z 𝒩 K E) (φ : T ⟶ Complete Z 𝒩 K)
    (n : T ⟶ 𝒩.N) : term (φ ≫ onComplete (lift f g ≫ (historyProductIso Z 𝒩 D E).inv)) n =
      lift (term (φ ≫ onComplete f) n) (term (φ ≫ onComplete g) n) := by
  rw [term_onComplete, term_onComplete, term_onComplete]
  exact lastValue_lift_pair f g _

/-! ## Suprema of histories of pairs -/

section Suprema

variable (s : Complete Z 𝒩 D ⟶ D.carrier) (t : Complete Z 𝒩 E ⟶ E.carrier)

/-- The supremum of a history of pairs, computed in the coordinates. -/
def productSup : Complete Z 𝒩 (D.product E) ⟶ (D.product E).carrier :=
  lift (onComplete (firstHistory Z 𝒩 D E) ≫ s) (onComplete (secondHistory Z 𝒩 D E) ≫ t)

theorem comp_productSup (φ : T ⟶ Complete Z 𝒩 (D.product E)) : φ ≫ productSup s t =
    lift ((φ ≫ onComplete (firstHistory Z 𝒩 D E)) ≫ s)
      ((φ ≫ onComplete (secondHistory Z 𝒩 D E)) ≫ t) := by
  rw [productSup, comp_lift, Category.assoc, Category.assoc]

theorem term_firstHistory (φ : T ⟶ Complete Z 𝒩 (D.product E)) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (firstHistory Z 𝒩 D E)) n = term φ n ≫ fst D.carrier E.carrier := by
  rw [term_onComplete, lastOutput_firstHistory, term]

theorem term_secondHistory (φ : T ⟶ Complete Z 𝒩 (D.product E)) (n : T ⟶ 𝒩.N) :
    term (φ ≫ onComplete (secondHistory Z 𝒩 D E)) n = term φ n ≫ snd D.carrier E.carrier := by
  rw [term_onComplete, lastOutput_secondHistory, term]

variable {s t}

/-- **Suprema of histories of pairs are pairs of suprema.** -/
theorem isHistorySup_productSup (hs : IsHistorySup s) (ht : IsHistorySup t) :
    IsHistorySup (productSup s t) := by
  intro T φ S e z
  have h₁ := hs (φ ≫ onComplete (firstHistory Z 𝒩 D E)) e (z ≫ fst D.carrier E.carrier)
  have h₂ := ht (φ ≫ onComplete (secondHistory Z 𝒩 D E)) e (z ≫ snd D.carrier E.carrier)
  rw [OmegaCat.product_relates, comp_productSup, Category.assoc e _ (fst _ _),
    Category.assoc e _ (snd _ _), lift_fst, lift_snd, h₁, h₂]
  constructor
  · rintro ⟨k₁, k₂⟩ V d n
    refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
    · have k := k₁ d n
      rwa [terms_app, ← Category.assoc, term_firstHistory, ← terms_app, ← Category.assoc] at k
    · have k := k₂ d n
      rwa [terms_app, ← Category.assoc, term_secondHistory, ← terms_app, ← Category.assoc] at k
  · intro k
    refine ⟨fun V d n => ?_, fun V d n => ?_⟩
    · have k := ((OmegaCat.product_relates _ _).mp (k d n)).1
      rwa [terms_app, ← Category.assoc, term_firstHistory, ← terms_app, ← Category.assoc]
    · have k := ((OmegaCat.product_relates _ _).mp (k d n)).2
      rwa [terms_app, ← Category.assoc, term_secondHistory, ← terms_app, ← Category.assoc]

/-- Two supremum maps of a separated order agree. -/
theorem IsHistorySup.unique {s s' : Complete Z 𝒩 D ⟶ D.carrier} (sep : D.IsSeparated)
    (hs : IsHistorySup s) (hs' : IsHistorySup s') : s = s' :=
  ((isHistorySup_iff s).mp hs).unique sep ((isHistorySup_iff s').mp hs')

/-- For algebras of `JΣ` it is the supremum in the product algebra. -/
theorem historySup_product (hN : Overt ρ σ 𝒩.N) (X Y : (Admitted.submonad ρ σ).Algebra) :
    historySup Z hN ((Admitted.submonad ρ σ).productAlgebra X Y) =
      productSup (historySup Z hN X) (historySup Z hN Y) :=
  (historySup_isSup hN ((Admitted.submonad ρ σ).productAlgebra X Y)).unique
    ((Admitted.submonad ρ σ).algebra_separated ((Admitted.submonad ρ σ).productAlgebra X Y))
    (isHistorySup_productSup (historySup_isSup hN X) (historySup_isSup hN Y))

theorem onComplete_comp (f : Causal Z 𝒩 K D) (g : Causal Z 𝒩 D E) :
    onComplete (f ≫ g) = onComplete f ≫ onComplete g :=
  congrArg CommaMorphism.left ((familiesOver ρ Z 𝒩).map_comp f g)

/-- The pair of two causal maps has the pair of the suprema. -/
theorem comp_productSup_lift (f : Causal Z 𝒩 K D) (g : Causal Z 𝒩 K E)
    (φ : T ⟶ Complete Z 𝒩 K) :
    φ ≫ onComplete (lift f g ≫ (historyProductIso Z 𝒩 D E).inv) ≫ productSup s t =
      lift (φ ≫ onComplete f ≫ s) (φ ≫ onComplete g ≫ t) := by
  have h₁ : onComplete (lift f g ≫ (historyProductIso Z 𝒩 D E).inv) ≫
      onComplete (firstHistory Z 𝒩 D E) = onComplete f := by
    rw [← onComplete_comp, Category.assoc]
    exact congrArg onComplete ((congrArg (lift f g ≫ ·) pairHistory_first).trans (lift_fst _ _))
  have h₂ : onComplete (lift f g ≫ (historyProductIso Z 𝒩 D E).inv) ≫
      onComplete (secondHistory Z 𝒩 D E) = onComplete g := by
    rw [← onComplete_comp, Category.assoc]
    exact congrArg onComplete ((congrArg (lift f g ≫ ·) pairHistory_second).trans (lift_snd _ _))
  rw [← Category.assoc, comp_productSup, Category.assoc φ, h₁, Category.assoc φ _
    (onComplete (secondHistory Z 𝒩 D E)), h₂, Category.assoc, Category.assoc]

variable (s t) in
/-- **`A : Hist D × Hist E → Hist K` realizes `F : D × E → K`**, with histories of pairs read as
pairs of histories. -/
def RealizesPair (r : Complete Z 𝒩 K ⟶ K.carrier)
    (A : historyDiagram Z 𝒩 D ⊗ historyDiagram Z 𝒩 E ⟶ historyDiagram Z 𝒩 K)
    (F : (D.product E).carrier ⊗ Z ⟶ K.carrier) : Prop :=
  Realizes (productSup s t) r ((historyProductIso Z 𝒩 D E).hom ≫ A) F

end Suprema

end InverseDiagram

end EffectiveDomainTheory
