import EffectiveDomainTheory.DomainTheory.SubmonadFreeHoms
import EffectiveDomainTheory.PartialFunctions.Guarded.Realization

/-!
# Complete histories as a hom-object (Definition 36.7)

* **The order on `ΦP`** for a diagram of posets `P` (`InverseDiagram.familyPoset`): compatible
  families are compared stage by stage. For histories this compares the terms
  (`InverseDiagram.complete_relates`).
* **`ΦHist D ≅ Mon(T, D)`** (`InverseDiagram.completeIso`), where `T` is `N` with its usual order
  (`NumeralObject.ordered`), and **`ΦHist K ≅ [J T, K]_Σ`** for an algebra `K`
  (`InverseDiagram.completeHomIso`), by free extension on hom-objects.
* **`s_K(x) = x^#(τ)`** for the greatest ideal `τ` of `T` (`InverseDiagram.historySup_eq_extend`).
  Evaluation at `τ` is a morphism of algebras, so `s_K` is one for the algebra structure of
  `[J T, K]_Σ` (`InverseDiagram.supremumHom`).
* **Constant histories** come from precomposition with the terminal map
  (`InverseDiagram.valueAt_constant`): the extension of `ā` has the value `a` at every ideal.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic NumeralObject Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}

/-! ## The numerals with their usual order -/

namespace NumeralObject

variable (𝒩 ρ) in
/-- **The poset `T`**: the numerals with their usual order. -/
def ordered : OmegaCat ρ :=
  OmegaCat.ofMatrix (A := 𝒩.N) 𝒩.le (fun _ i => 𝒩.le_refl i) fun _ _ _ _ h h' => 𝒩.le_trans h h'

@[simp] theorem ordered_carrier : (𝒩.ordered ρ).carrier = 𝒩.N := rfl

theorem ordered_relates (i j : T ⟶ 𝒩.N) :
    (𝒩.ordered ρ).relates i j ↔ 𝒩.le.Factors (lift i j) := by
  unfold OmegaCat.relates ordered
  rw [OmegaCat.matrix_ofMatrix]

variable (𝒩 ρ) in
theorem ordered_increasing : 𝒩.IsIncreasing (𝒩.ordered ρ) (fst 𝒩.N (𝟙_ C)) := fun T n γ => by
  rw [ordered_relates]
  exact (congrArg₂ (fun i j => 𝒩.le.Factors (lift i j)) (lift_fst n γ) (lift_fst _ γ)).mpr
    (𝒩.le_succ (𝒩.le_refl n))

variable (ρ) in
/-- **The greatest admitted ideal `τ` of `T`.** -/
def greatest (hN : Overt ρ σ 𝒩.N) : 𝟙_ C ⟶ ((Admitted.submonad ρ σ).obj (𝒩.ordered ρ)).carrier :=
  (Admitted.locus σ (𝒩.ordered ρ)).factorThru (chainIdeal (𝒩.ordered_increasing ρ))
    (chainIdeal_admitted hN _)

/-- Every numeral belongs to `τ`. -/
theorem mem_greatest (hN : Overt ρ σ 𝒩.N) (i : T ⟶ 𝒩.N) (t : T ⟶ 𝟙_ C) :
    (Admitted.submonad ρ σ).Mem (𝒩.ordered ρ) i (t ≫ greatest ρ hN) := by
  change Ideal.Mem _ i ((t ≫ greatest ρ hN) ≫ (Admitted.locus σ (𝒩.ordered ρ)).arrow)
  rw [Category.assoc, greatest, Subobject.factorThru_arrow]
  have k := term_mem_chainIdeal (𝒩.ordered_increasing ρ) i t
  exact (congrArg (fun j => Ideal.Mem (𝒩.ordered ρ) j _) (lift_fst i t)).mp k

end NumeralObject

namespace IdealSubmonad

variable (D : IdealSubmonad ρ) (X Y : D.Algebra)

/-- Evaluation at a point, as a monotone map. -/
def evaluatePoint (x : 𝟙_ C ⟶ X.A.carrier) : D.functionObject X Y ⟶ Y.A :=
  OmegaFunctor.ofArrow (D.valueAt X Y (𝟙 _) (toUnit _ ≫ x)) fun T f g h => by
    have k := (D.pointwise_iff X Y f g).mp h (𝟙 T) (toUnit T ≫ x)
    rw [Category.id_comp, Category.id_comp] at k
    rw [comp_valueAt, comp_valueAt, Category.comp_id, Category.comp_id, comp_toUnit_assoc,
      comp_toUnit_assoc]
    exact k

theorem evaluatePoint_app (x : 𝟙_ C ⟶ X.A.carrier) (f : T ⟶ (D.functionObject X Y).carrier) :
    f ≫ (D.evaluatePoint X Y x).arrow = D.valueAt X Y f (toUnit T ≫ x) := by
  refine (D.comp_valueAt X Y f _ _).trans ?_
  rw [Category.comp_id, comp_toUnit_assoc]

/-- **Evaluation at a point is a morphism of algebras** `[X, Y] → Y`. -/
def evaluateHom (x : 𝟙_ C ⟶ X.A.carrier) : D.functionAlgebra X Y ⟶ Y where
  f := D.evaluatePoint X Y x
  h := (D.preservesSup_iff (X := D.functionAlgebra X Y) (Y := Y) (D.evaluatePoint X Y x)).mpr
    fun T I z => by
      rw [← Category.assoc, evaluatePoint_app, value_functionSup, pointwiseValue_le]
      refine forall₄_congr fun U e p _ => ?_
      rw [evaluatePoint_app, comp_toUnit_assoc]

end IdealSubmonad

namespace InverseDiagram

/-! ## The order on compatible families -/

section Families

variable (P : OmegaCat (truthRepresentation X 𝒩 ρ))

private instance mono_projections (A B : InverseDiagram 𝒩 X) :
    Mono (lift (fst A B).arrow (snd A B).arrow) where
  right_cancellation f g h := by
    rw [comp_lift, comp_lift] at h
    refine prod_hom_ext ?_ ?_
    · simpa only [lift_fst] using congrArg (· ≫ fst _ _) h
    · simpa only [lift_snd] using congrArg (· ≫ snd _ _) h

/-- The relation `a ≤ b` between elements of the same stage, as a subobject. -/
def belowLocus : Subobject (P.carrier.total ⊗ P.carrier.total) :=
  Subobject.mk ((stages P.matrix).arrow ≫
    lift (fst P.carrier P.carrier).arrow (snd P.carrier P.carrier).arrow)

variable {P} in
theorem factors_belowLocus (a b : T ⟶ P.carrier.total) :
    (belowLocus P).Factors (lift a b) ↔ Below P a b := by
  rw [belowLocus, mk_factors_iff']
  constructor
  · rintro ⟨w, hw⟩
    rw [← Category.assoc, comp_lift] at hw
    refine ⟨w ≫ (stages P.matrix).arrow, ?_, ?_, Subobject.factors_comp_arrow _⟩
    · simpa only [lift_fst] using congrArg (· ≫ fst _ _) hw
    · simpa only [lift_snd] using congrArg (· ≫ snd _ _) hw
  · rintro ⟨w, rfl, rfl, hw⟩
    refine ⟨(stages P.matrix).factorThru w hw, ?_⟩
    rw [← Category.assoc, Subobject.factorThru_arrow, comp_lift]

/-- The stagewise order on compatible families. -/
def familyOrder : Subobject (compatibleObject ρ P.carrier ⊗ compatibleObject ρ P.carrier) :=
  forallOn ρ 𝒩.N (pull (lift (familyAt (snd _ _ ≫ fst _ _) (fst _ _))
    (familyAt (snd _ _ ≫ snd _ _) (fst _ _))) (belowLocus P))

variable {P} in
theorem factors_familyOrder (φ ψ : T ⟶ compatibleObject ρ P.carrier) :
    (familyOrder P).Factors (lift φ ψ) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      Below P (familyAt (e ≫ φ) n) (familyAt (e ≫ ψ) n) := by
  rw [familyOrder, holds_forallOn]
  refine forall₃_congr fun S e n => ?_
  rw [holds_pull, comp_lift, comp_familyAt, comp_familyAt, lift_snd_assoc, lift_snd_assoc,
    lift_fst, Category.assoc, Category.assoc, lift_fst, lift_snd, factors_belowLocus]

/-- **`ΦP`**: the compatible families of a diagram of posets, compared stage by stage. -/
def familyPoset : OmegaCat ρ :=
  OmegaCat.ofMatrix (A := compatibleObject ρ P.carrier) (familyOrder P)
    (fun _ φ => (factors_familyOrder φ φ).mpr fun _ _ _ => below_refl P _)
    (fun _ _ _ _ h h' => (factors_familyOrder _ _).mpr fun _ e n =>
      below_trans ((factors_familyOrder _ _).mp h e n) ((factors_familyOrder _ _).mp h' e n))

@[simp] theorem familyPoset_carrier : (familyPoset P).carrier = compatibleObject ρ P.carrier := rfl

variable {P} in
theorem familyPoset_relates (φ ψ : T ⟶ compatibleObject ρ P.carrier) :
    (familyPoset P).relates φ ψ ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      Below P (familyAt (e ≫ φ) n) (familyAt (e ≫ ψ) n) := by
  unfold OmegaCat.relates familyPoset
  rw [OmegaCat.matrix_ofMatrix, factors_familyOrder]

variable {P} {Q : OmegaCat (truthRepresentation X 𝒩 ρ)}

/-- `Φf` for a morphism of diagrams of posets. -/
def familyPosetMap (f : P ⟶ Q) : familyPoset P ⟶ familyPoset Q :=
  OmegaFunctor.ofArrow (P := familyPoset P) (Q := familyPoset Q)
    ((familiesOver ρ X 𝒩).map f.arrow).left fun T φ ψ h =>
      (familyPoset_relates _ _).mpr fun S e n => by
        have k := below_map f ((familyPoset_relates φ ψ).mp h e n)
        rw [← familyAt_map, ← familyAt_map, Category.assoc, Category.assoc] at k
        exact k

end Families

/-! ## Complete histories -/

section Complete

/-- The order on complete histories compares the terms. -/
theorem complete_relates (φ ψ : T ⟶ Complete X 𝒩 D) :
    (familyPoset (histories X 𝒩 D)).relates φ ψ ↔
      φ ≫ familiesBase ρ _ = ψ ≫ familiesBase ρ _ ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
        D.relates (term (e ≫ φ) n) (term (e ≫ ψ) n) := by
  have key : (familyPoset (histories X 𝒩 D)).relates φ ψ ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      Below (histories X 𝒩 D) (familyAt (A := historyDiagram X 𝒩 D) (e ≫ φ) n)
        (familyAt (A := historyDiagram X 𝒩 D) (e ≫ ψ) n) :=
    familyPoset_relates (P := histories X 𝒩 D) φ ψ
  rw [key]
  constructor
  · intro h
    constructor
    · have k := ((below_histories _ _).mp (h (𝟙 T) (𝒩.zeroAt T))).2.1
      rwa [familyAt_base, familyAt_base, Category.id_comp, Category.id_comp] at k
    · intro S e n
      have k := ((below_histories _ _).mp (h e n)).2.2 (𝟙 S) n
      rw [Category.id_comp, Category.id_comp] at k
      change D.relates (entry (upTo (e ≫ φ) n) n) (entry (upTo (e ≫ ψ) n) n) at k
      rwa [entry_upTo _ (𝒩.le_refl n), entry_upTo _ (𝒩.le_refl n)] at k
  · rintro ⟨hb, h⟩ S e n
    refine (below_histories _ _).mpr ⟨?_, ?_, fun V d i => ?_⟩
    · rw [familyAt_stage, familyAt_stage]
    · rw [familyAt_base, familyAt_base, Category.assoc, Category.assoc, hb]
    · change D.relates (entry (d ≫ upTo (e ≫ φ) n) i) (entry (d ≫ upTo (e ≫ ψ) n) i)
      have hm := 𝒩.min_le_right ρ i (d ≫ n)
      rw [comp_upTo, comp_upTo, ← entry_min (upTo (d ≫ e ≫ φ) _), upTo_len,
        ← entry_min (upTo (d ≫ e ≫ ψ) _), upTo_len, entry_upTo _ hm, entry_upTo _ hm,
        ← Category.assoc, ← Category.assoc]
      exact h (d ≫ e) _

theorem separated_complete (h : D.IsSeparated) : (familyPoset (histories X 𝒩 D)).IsSeparated := by
  intro T φ ψ h₁ h₂
  obtain ⟨hb, h₁⟩ := (complete_relates φ ψ).mp h₁
  exact history_ext hb fun S e n => h (h₁ e n) (((complete_relates ψ φ).mp h₂).2 e n)

variable (𝒩 D) in
/-- A complete history is a monotone map on `T`. -/
theorem exists_termsFamily : ∃ g : Complete (𝟙_ C) 𝒩 D ⟶
      (OmegaCat.functorObject (𝒩.ordered ρ) D).carrier,
    ∀ ⦃T : C⦄ (φ : T ⟶ Complete (𝟙_ C) 𝒩 D) (n : T ⟶ 𝒩.N),
      IdealSubmonad.monotoneAt (P := 𝒩.ordered ρ) (φ ≫ g) n = term φ n := by
  obtain ⟨g, hg⟩ := IdealSubmonad.exists_monotone_family (P := 𝒩.ordered ρ) (Q := D)
    (terms (𝟙 (Complete (𝟙_ C) 𝒩 D))) fun T φ m n h => by
      refine (congrArg₂ D.relates (terms_app _ φ m) (terms_app _ φ n)).mpr ?_
      exact term_mono _ ((ordered_relates m n).mp h)
  refine ⟨g, fun T φ n => (hg φ n).trans ((terms_app _ φ n).trans ?_)⟩
  rw [Category.comp_id]

variable (𝒩 D) in
/-- The monotone map `T → D` of the terms of a complete history. -/
def termsFamily : familyPoset (histories (𝟙_ C) 𝒩 D) ⟶
    OmegaCat.functorObject (𝒩.ordered ρ) D :=
  OmegaFunctor.ofArrow (P := familyPoset (histories (𝟙_ C) 𝒩 D)) (exists_termsFamily 𝒩 D).choose
    fun T φ ψ h => (IdealSubmonad.monotone_relates _ _).mpr fun S e n => by
      have hs := (exists_termsFamily 𝒩 D).choose_spec
      rw [← Category.assoc, ← Category.assoc]
      refine (congrArg₂ D.relates (hs (e ≫ φ) n) (hs (e ≫ ψ) n)).mpr ?_
      exact ((complete_relates φ ψ).mp h).2 e n

theorem termsFamily_app (φ : T ⟶ Complete (𝟙_ C) 𝒩 D) (n : T ⟶ 𝒩.N) :
    IdealSubmonad.monotoneAt (P := 𝒩.ordered ρ) (φ ≫ (termsFamily 𝒩 D).arrow) n = term φ n :=
  (exists_termsFamily 𝒩 D).choose_spec φ n

variable (𝒩 D) in
theorem exists_ofMonotone : ∃ s : (OmegaCat.functorObject (𝒩.ordered ρ) D).carrier ⟶
    Complete (𝟙_ C) 𝒩 D, s ≫ (termsFamily 𝒩 D).arrow = 𝟙 _ := by
  let M := (OmegaCat.functorObject (𝒩.ordered ρ) D).carrier
  let a : 𝒩.N ⊗ M ⟶ D.carrier :=
    IdealSubmonad.monotoneAt (P := 𝒩.ordered ρ) (snd 𝒩.N M) (fst 𝒩.N M)
  have ha : ∀ {T : C} (g : T ⟶ M) (n : T ⟶ 𝒩.N),
      lift n g ≫ a = IdealSubmonad.monotoneAt (P := 𝒩.ordered ρ) g n := by
    intro T g n
    refine (IdealSubmonad.comp_monotoneAt _ _ _).trans ?_
    exact congrArg₂ (fun g n => IdealSubmonad.monotoneAt (P := 𝒩.ordered ρ) g n) (lift_snd n g)
      (lift_fst n g)
  obtain ⟨φ, -, hφ⟩ := exists_history (X := 𝟙_ C) (D := D) (a := a) (fun T n g => by
    rw [ha, ha]
    exact IdealSubmonad.monotoneAt_mono (P := 𝒩.ordered ρ) g
      ((ordered_relates _ _).mpr (𝒩.le_succ (𝒩.le_refl n)))) (toUnit _)
  refine ⟨φ, IdealSubmonad.monotoneAt_ext fun T e n => ?_⟩
  rw [← Category.assoc, termsFamily_app, ← terms_app, hφ, ha, Category.comp_id]

variable (𝒩) in
/-- **`ΦHist D ≅ Mon(T, D)`**, for a separated poset `D`. -/
def completeIso (h : D.IsSeparated) :
    familyPoset (histories (𝟙_ C) 𝒩 D) ≅ OmegaCat.functorObject (𝒩.ordered ρ) D :=
  OmegaCat.isoOfSection (termsFamily 𝒩 D) (separated_complete h) (exists_ofMonotone 𝒩 D).choose
    (exists_ofMonotone 𝒩 D).choose_spec fun T φ ψ hle => (complete_relates φ ψ).mpr
      ⟨toUnit_unique _ _, fun S e n => by
        have k := (IdealSubmonad.monotone_relates _ _).mp hle e n
        rw [← Category.assoc, ← Category.assoc] at k
        exact (congrArg₂ D.relates (termsFamily_app (e ≫ φ) n) (termsFamily_app (e ≫ ψ) n)).mp k⟩

end Complete

/-! ## Complete histories of an algebra -/

section Algebras

variable (𝒩) (K : (Admitted.submonad ρ σ).Algebra)

/-- The free algebra `J T`. -/
abbrev freeOrdered (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (𝒩 : NumeralObject C) :
    (Admitted.submonad ρ σ).Algebra := (Admitted.submonad ρ σ).monad.free.obj (𝒩.ordered ρ)

/-- **`ΦHist K ≅ [J T, K]_Σ`**: a complete history `x` corresponds to its extension `x^#`. -/
def completeHomIso : familyPoset (histories (𝟙_ C) 𝒩 K.A) ≅
    (Admitted.submonad ρ σ).functionObject (freeOrdered ρ σ 𝒩) K :=
  completeIso 𝒩 ((Admitted.submonad ρ σ).algebra_separated K) ≪≫
    ((Admitted.submonad ρ σ).freeHomIso (𝒩.ordered ρ) K).symm

variable {𝒩 K}

/-- **The value `x^#(I)`** is the least upper bound of the terms `x_n`, `n ∈ I`. -/
theorem valueAt_complete_le (φ : T ⟶ Complete (𝟙_ C) 𝒩 K.A)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.ordered ρ)).carrier) (z : T ⟶ K.A.carrier) :
    K.A.relates ((Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K
      (φ ≫ (completeHomIso 𝒩 K).hom.arrow) I) z ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
        (Admitted.submonad ρ σ).Mem (𝒩.ordered ρ) n (e ≫ I) →
          K.A.relates (term (e ≫ φ) n) (e ≫ z) := by
  have k : (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K
      (φ ≫ (completeHomIso 𝒩 K).hom.arrow) I =
        lift I (φ ≫ (termsFamily 𝒩 K.A).arrow) ≫
          (Admitted.submonad ρ σ).extendValue (𝒩.ordered ρ) K := by
    refine (congrArg (fun f => (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K f I)
      (Category.assoc φ _ _).symm).trans ?_
    exact (Admitted.submonad ρ σ).valueAt_extend (φ ≫ (termsFamily 𝒩 K.A).arrow) I
  rw [k, IdealSubmonad.extendValue_le]
  refine forall₄_congr fun S e n _ => ?_
  rw [← Category.assoc]
  exact iff_of_eq (congrArg (K.A.relates · _) (termsFamily_app (e ≫ φ) n))

/-- At a principal ideal the extension has the term as its value. -/
theorem valueAt_complete_unit (φ : T ⟶ Complete (𝟙_ C) 𝒩 K.A) (n : T ⟶ 𝒩.N) :
    (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K (φ ≫ (completeHomIso 𝒩 K).hom.arrow)
      ((n : T ⟶ (𝒩.ordered ρ).carrier) ≫ ((Admitted.submonad ρ σ).unit (𝒩.ordered ρ)).arrow) =
        term φ n := by
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates ((Admitted.submonad ρ σ).valueAt
      (freeOrdered ρ σ 𝒩) K (φ ≫ (completeHomIso 𝒩 K).hom.arrow)
        ((n : T ⟶ (𝒩.ordered ρ).carrier) ≫
          ((Admitted.submonad ρ σ).unit (𝒩.ordered ρ)).arrow)) z ↔ K.A.relates (term φ n) z := by
    intro z
    rw [valueAt_complete_le]
    constructor
    · intro h
      have k := h (𝟙 T) n (by
        rw [Category.id_comp, IdealSubmonad.mem_unit]
        exact OmegaCat.refl _ _)
      rwa [Category.id_comp, Category.id_comp] at k
    · intro h S e m hm
      rw [← Category.assoc, IdealSubmonad.mem_unit] at hm
      have k := K.A.reindex e h
      rw [comp_term] at k
      exact K.A.trans (term_mono _ ((ordered_relates _ _).mp hm)) k
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

/-- **`s_K(x) = x^#(τ)`.** -/
theorem historySup_eq_extend (hN : Overt ρ σ 𝒩.N) (φ : T ⟶ Complete (𝟙_ C) 𝒩 K.A) :
    φ ≫ historySup (𝟙_ C) hN K = (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K
      (φ ≫ (completeHomIso 𝒩 K).hom.arrow) (toUnit T ≫ greatest ρ hN) := by
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates (φ ≫ historySup (𝟙_ C) hN K) z ↔
      K.A.relates ((Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K
        (φ ≫ (completeHomIso 𝒩 K).hom.arrow) (toUnit T ≫ greatest ρ hN)) z := by
    intro z
    rw [valueAt_complete_le]
    have k := historySup_isSup (X := 𝟙_ C) hN K φ (𝟙 T) z
    rw [Category.id_comp] at k
    refine k.trans (forall₃_congr fun S e n => ?_)
    rw [Category.comp_id, terms_app]
    refine ⟨fun h _ => h, fun h => h ?_⟩
    rw [← Category.assoc]
    exact mem_greatest hN n _
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

variable (K) in
/-- **`s_K` is a morphism of algebras** `[J T, K]_Σ → K`: evaluation at `τ`. -/
def supremumHom (hN : Overt ρ σ 𝒩.N) :
    (Admitted.submonad ρ σ).functionAlgebra (freeOrdered ρ σ 𝒩) K ⟶ K :=
  (Admitted.submonad ρ σ).evaluateHom (freeOrdered ρ σ 𝒩) K (greatest ρ hN)

variable (K) in
theorem completeHomIso_supremumHom (hN : Overt ρ σ 𝒩.N) :
    (completeHomIso 𝒩 K).hom.arrow ≫ (supremumHom K hN).f.arrow = historySup (𝟙_ C) hN K := by
  have k := historySup_eq_extend (K := K) hN (𝟙 (Complete (𝟙_ C) 𝒩 K.A))
  have k' := (Admitted.submonad ρ σ).evaluatePoint_app (freeOrdered ρ σ 𝒩) K (greatest ρ hN)
    (𝟙 (Complete (𝟙_ C) 𝒩 K.A) ≫ (completeHomIso 𝒩 K).hom.arrow)
  refine Eq.trans ?_ (k'.trans (k.symm.trans (Category.id_comp _)))
  exact congrArg (· ≫ (supremumHom K hN).f.arrow) (Category.id_comp _).symm

/-- **Constant histories come from the terminal map** `J T → 1`: the extension of `ā` has the value
`a` at every ideal. -/
theorem valueAt_constant (d : T ⟶ K.A.carrier)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.ordered ρ)).carrier) :
    (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K
      ((lift d (toUnit T) ≫ constantHistory (𝟙_ C) 𝒩 K.A) ≫ (completeHomIso 𝒩 K).hom.arrow) I =
        d := by
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates ((Admitted.submonad ρ σ).valueAt
      (freeOrdered ρ σ 𝒩) K ((lift d (toUnit T) ≫ constantHistory (𝟙_ C) 𝒩 K.A) ≫
        (completeHomIso 𝒩 K).hom.arrow) I) z ↔ K.A.relates d z := by
    intro z
    rw [valueAt_complete_le]
    have ht : ∀ {S : C} (e : S ⟶ T) (n : S ⟶ 𝒩.N),
        term (e ≫ lift d (toUnit T) ≫ constantHistory (𝟙_ C) 𝒩 K.A) n = e ≫ d := by
      intro S e n
      rw [← Category.assoc, comp_lift, constantHistory_term]
    constructor
    · intro h
      obtain ⟨S, e, he, n, hn⟩ := Ideal.inhabited (𝒩.ordered ρ)
        (I ≫ ((Admitted.submonad ρ σ).locus (𝒩.ordered ρ)).arrow)
      have k := h e n (by
        rw [IdealSubmonad.Mem, Category.assoc]
        exact hn)
      rw [ht] at k
      exact K.A.reflect e k
    · intro h S e n _
      rw [ht]
      exact K.A.reindex e h
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

end Algebras

end InverseDiagram

end EffectiveDomainTheory
