import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryHoms
import EffectiveDomainTheory.PartialFunctions.Guarded.StageImages
import EffectiveDomainTheory.PartialFunctions.Guarded.StageMorphisms
import EffectiveDomainTheory.PartialFunctions.Recursion.AlgebraRecursion

/-!
# The least-solution operator as a composite of algebra morphisms (after Theorem 36.12)

Let `K` be an algebra of `JΣ`. Complete histories in `K` form an algebra `ΦHist K`, whose suprema
are componentwise (`InverseDiagram.completeAlgebra`, `InverseDiagram.term_completeSup_le`). It is
`[J T, K]_Σ` (`InverseDiagram.completeAlgebraIso`).

* **Admitted suprema of compatible families are componentwise**: if `y : Hist K → Hist L` is a
  morphism of algebras at each stage, then `Φy : ΦHist K → ΦHist L` is a morphism of algebras
  (`InverseDiagram.completeHom`).
* The constant histories `K → ΦHist K` and `s_K : ΦHist K → K` are morphisms of algebras
  (`InverseDiagram.constantHom`, `InverseDiagram.supremumOfHistory`).
* **The least-solution operator** takes `X = [D, D]_Σ`, `F = ev`, `A = Hist ev` and `λ = σ_D`. The
  composite `[D, D]_Σ → ΦHist [D, D]_Σ → ΦHist D → D` is a morphism of algebras
  (`InverseDiagram.leastOperator`). On `f` it computes `⋁_n f^{n+1}(⊥)`
  (`InverseDiagram.leastOperator_isChainSup`), and it is the operator of Proposition 34.8
  (`InverseDiagram.leastOperator_eq_lfp`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice NumeralObject StagedAlgebra

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable {K L : (Admitted.submonad ρ σ).Algebra}

/-! ## The algebra of complete histories -/

/-- The poset of complete histories in `D`. -/
abbrev completePoset (𝒩 : NumeralObject C) (D : OmegaCat ρ) : OmegaCat ρ :=
  familyPoset (histories (𝟙_ C) 𝒩 D)

/-- The order on complete histories over the point compares the terms. -/
theorem completePoset_relates {D : OmegaCat ρ} (φ ψ : T ⟶ Complete (𝟙_ C) 𝒩 D) :
    (completePoset 𝒩 D).relates φ ψ ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      D.relates (term (e ≫ φ) n) (term (e ≫ ψ) n) :=
  (complete_relates φ ψ).trans (and_iff_right (toUnit_unique _ _))

variable (𝒩 K) in
/-- **`ΦHist K` is an algebra**, isomorphic to `[J T, K]_Σ`. -/
def completeAlgebra : (Admitted.submonad ρ σ).Algebra :=
  (Admitted.submonad ρ σ).algebraOfSup (P := completePoset 𝒩 K.A)
    (((Admitted.submonad ρ σ).map (completeHomIso 𝒩 K).hom ≫
      ((Admitted.submonad ρ σ).functionAlgebra (freeOrdered ρ σ 𝒩) K).a) ≫
        (completeHomIso 𝒩 K).inv)
    (separated_complete ((Admitted.submonad ρ σ).algebra_separated K)) (by
      have h := Ideal.adjoint_comp (Ideal.adjoint_comp
        ((Admitted.submonad ρ σ).adjoint_map (OmegaFunctor.isAdjoint_of_iso (completeHomIso 𝒩 K)))
          ((Admitted.submonad ρ σ).algebra_sup_adjoint
            ((Admitted.submonad ρ σ).functionAlgebra (freeOrdered ρ σ 𝒩) K)))
              (OmegaFunctor.isAdjoint_of_iso (completeHomIso 𝒩 K).symm)
      have e : (completeHomIso 𝒩 K).hom ≫ (Admitted.submonad ρ σ).unit _ ≫
          (Admitted.submonad ρ σ).map (completeHomIso 𝒩 K).inv =
            (Admitted.submonad ρ σ).unit (completePoset 𝒩 K.A) := by
        have k := (Admitted.submonad ρ σ).monad.η.naturality (completeHomIso 𝒩 K).inv
        refine (congrArg ((completeHomIso 𝒩 K).hom ≫ ·) k.symm).trans ?_
        exact Iso.hom_inv_id_assoc (completeHomIso 𝒩 K) _
      rw [← e]
      exact h)

@[simp] theorem completeAlgebra_A : (completeAlgebra 𝒩 K).A = completePoset 𝒩 K.A := rfl

variable (𝒩 K) in
/-- `ΦHist K ≅ [J T, K]_Σ`, as algebras. -/
def completeAlgebraIso : completeAlgebra 𝒩 K ≅
    (Admitted.submonad ρ σ).functionAlgebra (freeOrdered ρ σ 𝒩) K :=
  (Admitted.submonad ρ σ).algebraIsoOfIso (X := completeAlgebra 𝒩 K) (completeHomIso 𝒩 K)

/-- **Admitted suprema of complete histories are componentwise**: `(⋁ I)_n` is the least upper bound
of the terms `φ_n` for `φ ∈ I`. -/
theorem term_completeSup_le (I : T ⟶ ((Admitted.submonad ρ σ).obj (completePoset 𝒩 K.A)).carrier)
    (n : T ⟶ 𝒩.N) (z : T ⟶ K.A.carrier) :
    K.A.relates (term (I ≫ (completeAlgebra 𝒩 K).a.arrow) n) z ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (φ : S ⟶ Complete (𝟙_ C) 𝒩 K.A),
        (Admitted.submonad ρ σ).Mem (completePoset 𝒩 K.A) φ (e ≫ I) →
          K.A.relates (term φ (e ≫ n)) (e ≫ z) := by
  let J := I ≫ ((Admitted.submonad ρ σ).map (completeHomIso 𝒩 K).hom).arrow
  let x : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.ordered ρ)).carrier :=
    (n : T ⟶ (𝒩.ordered ρ).carrier) ≫ ((Admitted.submonad ρ σ).unit (𝒩.ordered ρ)).arrow
  have hx : ∀ ⦃S : C⦄ (e : S ⟶ T) (φ : S ⟶ Complete (𝟙_ C) 𝒩 K.A),
      (Admitted.submonad ρ σ).valueAt (freeOrdered ρ σ 𝒩) K (φ ≫ (completeHomIso 𝒩 K).hom.arrow)
        (e ≫ x) = term φ (e ≫ n) := fun S e φ => by
    have k := valueAt_complete_unit φ (e ≫ n)
    have e₁ : e ≫ x = ((e ≫ n : S ⟶ 𝒩.N) : S ⟶ (𝒩.ordered ρ).carrier) ≫
        ((Admitted.submonad ρ σ).unit (𝒩.ordered ρ)).arrow := (Category.assoc _ _ _).symm
    rw [e₁]
    exact k
  have h₁ : (I ≫ (completeAlgebra 𝒩 K).a.arrow) ≫ (completeHomIso 𝒩 K).hom.arrow =
      J ≫ ((Admitted.submonad ρ σ).functionAlgebra (freeOrdered ρ σ 𝒩) K).a.arrow := by
    have k := congrArg (fun g => I ≫ g.arrow) (completeAlgebraIso 𝒩 K).hom.h
    refine (Category.assoc _ _ _).trans (k.symm.trans ?_)
    exact (Category.assoc _ _ _).symm
  have h₂ := hx (𝟙 T) (I ≫ (completeAlgebra 𝒩 K).a.arrow)
  rw [Category.id_comp, Category.id_comp] at h₂
  have h₃ : term (I ≫ (completeAlgebra 𝒩 K).a.arrow) n =
      lift J x ≫ (Admitted.submonad ρ σ).pointwiseValue (freeOrdered ρ σ 𝒩) K := by
    rw [← (Admitted.submonad ρ σ).value_functionSup, ← h₁]
    exact h₂.symm
  rw [h₃, (Admitted.submonad ρ σ).pointwiseValue_le]
  constructor
  · intro h S e φ hφ
    rw [← hx]
    refine h e _ ?_
    rw [← Category.assoc]
    exact (Admitted.submonad ρ σ).mem_map_of_mem (completeHomIso 𝒩 K).hom hφ
  · intro h S e f hf
    rw [← Category.assoc, (Admitted.submonad ρ σ).mem_map] at hf
    obtain ⟨U, d, hd, φ, hφ, hfφ⟩ := hf
    have := hd
    refine K.A.reflect d ?_
    rw [(Admitted.submonad ρ σ).comp_valueAt]
    refine K.A.trans ((Admitted.submonad ρ σ).value_relates _ _ hfφ
      ((freeOrdered ρ σ 𝒩).A.refl _)) ?_
    have k := h (d ≫ e) φ (by rwa [Category.assoc])
    rw [← hx, Category.assoc, Category.assoc] at k
    exact k

/-! ## The three factors -/

/-- A map which is monotone and preserves the terms' upper bounds is a morphism of algebras into
complete histories. -/
private def homOfTerms {A : (Admitted.submonad ρ σ).Algebra}
    (g : A.A.carrier ⟶ Complete (𝟙_ C) 𝒩 L.A)
    (hm : ∀ ⦃T : C⦄ (a b : T ⟶ A.A.carrier) (n : T ⟶ 𝒩.N), A.A.relates a b →
      L.A.relates (term (a ≫ g) n) (term (b ≫ g) n))
    (hs : ∀ ⦃T : C⦄ (I : T ⟶ ((Admitted.submonad ρ σ).obj A.A).carrier) (n : T ⟶ 𝒩.N)
      (z : T ⟶ L.A.carrier), (∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ A.A.carrier),
        (Admitted.submonad ρ σ).Mem A.A p (e ≫ I) →
          L.A.relates (term (p ≫ g) (e ≫ n)) (e ≫ z)) →
            L.A.relates (term ((I ≫ A.a.arrow) ≫ g) n) z) : A ⟶ completeAlgebra 𝒩 L where
  f := OmegaFunctor.ofArrow (P := A.A) (Q := completePoset 𝒩 L.A) g fun T a b h =>
    (completePoset_relates _ _).mpr fun S e n => by
      rw [← Category.assoc, ← Category.assoc]
      exact hm _ _ n (A.A.reindex e h)
  h := ((Admitted.submonad ρ σ).preservesSup_iff (X := A) (Y := completeAlgebra 𝒩 L) _).mpr
    fun T I ψ => by
      constructor
      · intro h S e p hp
        refine (completePoset 𝒩 L.A).trans ?_ ((completePoset 𝒩 L.A).reindex e h)
        refine (completePoset_relates _ _).mpr fun U d n => ?_
        have k := hm (d ≫ p) (d ≫ (e ≫ I) ≫ A.a.arrow) n
          (A.A.reindex d ((Admitted.submonad ρ σ).le_sup A hp))
        simp only [Category.assoc] at k
        exact k
      · intro h
        refine (completePoset_relates _ _).mpr fun S e n => ?_
        have k := hs (e ≫ I) n (term (e ≫ ψ) n) fun U d p hp => by
          have k := (completePoset_relates _ _).mp (h (d ≫ e) p (by rwa [Category.assoc])) (𝟙 U)
            (d ≫ n)
          rw [Category.id_comp, Category.id_comp] at k
          rw [comp_term, ← Category.assoc]
          exact k
        simp only [Category.assoc] at k
        exact k

variable (𝒩 K) in
/-- **The constant histories `K → ΦHist K` are a morphism of algebras.** -/
def constantHom : K ⟶ completeAlgebra 𝒩 K :=
  homOfTerms (lift (𝟙 _) (toUnit _) ≫ constantHistory (𝟙_ C) 𝒩 K.A)
    (fun T a b n h => by
      simpa only [comp_lift_assoc, Category.comp_id, constantHistory_term] using h)
    (fun T I n z h => by
      rw [comp_lift_assoc, Category.comp_id, constantHistory_term]
      refine ((Admitted.submonad ρ σ).algebra_sup_le K I z).mpr fun S e p hp => ?_
      have k := h e p hp
      rwa [comp_lift_assoc, Category.comp_id, constantHistory_term] at k)

theorem constantHom_arrow : (constantHom 𝒩 K).f.arrow =
    lift (𝟙 _) (toUnit _) ≫ constantHistory (𝟙_ C) 𝒩 K.A := rfl

theorem term_constantHom (a : T ⟶ K.A.carrier) (n : T ⟶ 𝒩.N) :
    term (a ≫ (constantHom 𝒩 K).f.arrow) n = a := by
  rw [constantHom_arrow, comp_lift_assoc, Category.comp_id, constantHistory_term]

variable (K) in
/-- **`s_K : ΦHist K → K` is a morphism of algebras.** -/
def supremumOfHistory (hN : Overt ρ σ 𝒩.N) : completeAlgebra 𝒩 K ⟶ K :=
  (completeAlgebraIso 𝒩 K).hom ≫ supremumHom K hN

theorem supremumOfHistory_arrow (hN : Overt ρ σ 𝒩.N) :
    (supremumOfHistory K hN).f.arrow = historySup (𝟙_ C) hN K := completeHomIso_supremumHom K hN

section Stagewise

variable [∀ S : C, MonoidalClosed (Over S)]

/-- The prefix `φ_{≤ n}`, as an element over the stage `n`. -/
abbrev prefixOver (φ : T ⟶ Complete (𝟙_ C) 𝒩 K.A) (n : T ⟶ 𝒩.N) :
    Over.mk (lift n (toUnit T)) ⟶ family (historyDiagram (𝟙_ C) 𝒩 K.A) :=
  Over.homMk (familyAt φ n) (by
    change familyAt φ n ≫ lift _ _ = _
    rw [comp_lift, familyAt_stage]
    exact congrArg (lift n) (toUnit_unique _ _))

/-- The terms of `Φy(φ)` are the last entries of the values of `y` on the prefixes of `φ`. -/
theorem term_eq_valueEntry (y : Causal (𝟙_ C) 𝒩 K.A L.A) (φ : T ⟶ Complete (𝟙_ C) 𝒩 K.A)
    (n : T ⟶ 𝒩.N) : term (φ ≫ onComplete y) n = valueEntry y (prefixOver φ n) n := by
  have h : upTo (φ ≫ onComplete y) n = prefixOf (X := 𝟙_ C) (𝒩 := 𝒩) (D := L.A)
      (familyAt φ n ≫ y.arrow) := by rw [upTo, familyAt_map]
  rw [← entry_upTo (φ ≫ onComplete y) (𝒩.le_refl n), h]
  rfl

/-- The entries of a prefix of a complete history. -/
theorem entry_upTo_min {D : OmegaCat ρ} (φ : T ⟶ Complete X 𝒩 D) (n i : T ⟶ 𝒩.N) :
    entry (upTo φ n) i = term φ (lift i n ≫ 𝒩.min ρ) := by
  rw [← entry_min (upTo φ n), upTo_len, entry_upTo _ (𝒩.min_le_right ρ i n)]

/-- The prefix `φ_{≤ n(t)}` of a generic complete history, over the stage `n`. -/
private def genericPrefix (n : T ⟶ 𝒩.N) : timesOver (lift n (toUnit T)) (completePoset 𝒩 K.A) ⟶
    family (historyDiagram (𝟙_ C) 𝒩 K.A) :=
  Over.homMk (familyAt (fst (Complete (𝟙_ C) 𝒩 K.A) T) (snd _ _ ≫ n)) (by
    change familyAt _ _ ≫ lift _ _ = snd _ _ ≫ lift n (toUnit T)
    rw [comp_lift, familyAt_stage, comp_lift]
    exact congrArg (lift _) (toUnit_unique _ _))

private theorem pairOver_genericPrefix (n : T ⟶ 𝒩.N) {V : Over (𝒩.N ⊗ 𝟙_ C)}
    (φ : V.left ⟶ Complete (𝟙_ C) 𝒩 K.A) (e : V ⟶ Over.mk (lift n (toUnit T))) :
    (pairOver (P := completePoset 𝒩 K.A) φ e ≫ genericPrefix n).left = familyAt φ (e.left ≫ n) := by
  change lift φ e.left ≫ familyAt _ _ = _
  rw [comp_familyAt]
  exact congrArg₂ familyAt (lift_fst (X := Complete (𝟙_ C) 𝒩 K.A) φ e.left)
    (lift_snd_assoc (X := Complete (𝟙_ C) 𝒩 K.A) φ e.left n)

private theorem monotone_genericPrefix (n : T ⟶ 𝒩.N) :
    MonotoneOver (Q := fibres (histories (𝟙_ C) 𝒩 K.A)) (genericPrefix (K := K) n) := by
  intro V e φ ψ h
  refine (fibres_relates _ _ _).mpr ?_
  rw [pairOver_genericPrefix, pairOver_genericPrefix]
  have k := (familyPoset_relates φ ψ).mp h (𝟙 _) (e.left ≫ n)
  rwa [Category.id_comp, Category.id_comp] at k

/-- The prefix of a supremum lies below the supremum of the prefixes. -/
private theorem prefixOver_sup_le (I : T ⟶ ((Admitted.submonad ρ σ).obj
      (completePoset 𝒩 K.A)).carrier) (n : T ⟶ 𝒩.N)
    (J : Over.mk (lift n (toUnit T)) ⟶ idealFamily σ (histories (𝟙_ C) 𝒩 K.A))
    (hJ : ∀ ⦃V : Over (𝒩.N ⊗ 𝟙_ C)⦄ (e : V ⟶ Over.mk (lift n (toUnit T)))
      (φ : V.left ⟶ Complete (𝟙_ C) 𝒩 K.A),
        (Admitted.submonad ρ σ).Mem (completePoset 𝒩 K.A) φ (e.left ≫ I) →
          (JSigma ρ σ (𝒩.N ⊗ 𝟙_ C)).Mem (fibres (histories (𝟙_ C) 𝒩 K.A))
            (pairOver (P := completePoset 𝒩 K.A) φ e ≫ genericPrefix n) (e ≫ J)) :
    (fibres (histories (𝟙_ C) 𝒩 K.A)).relates
      (prefixOver (I ≫ (completeAlgebra 𝒩 K).a.arrow) n)
        (J ≫ (historyAlgebra (𝟙_ C) 𝒩 K).algebra.a.arrow) := by
  let x : Over.mk (lift n (toUnit T)) ⟶ family (historyDiagram (𝟙_ C) 𝒩 K.A) :=
    J ≫ (historyAlgebra (𝟙_ C) 𝒩 K).algebra.a.arrow
  refine (fibres_relates (histories (𝟙_ C) 𝒩 K.A) _ x).mpr ((below_histories _ _).mpr
    ⟨?_, toUnit_unique _ _, fun S e i => ?_⟩)
  · exact (familyAt_stage _ _).trans ((family_stage (A := historyDiagram (𝟙_ C) 𝒩 K.A) x).trans
      (lift_fst _ _)).symm
  · change K.A.relates (entry (e ≫ upTo (I ≫ (completeAlgebra 𝒩 K).a.arrow) n) i) _
    rw [comp_upTo, entry_upTo_min, ← Category.assoc, term_completeSup_le]
    intro U d φ hφ
    let c : Over.mk ((d ≫ e) ≫ lift n (toUnit T)) ⟶ Over.mk (lift n (toUnit T)) := over (d ≫ e)
    have h₁ := (JSigma ρ σ (𝒩.N ⊗ 𝟙_ C)).le_sup (historyAlgebra (𝟙_ C) 𝒩 K).algebra
      (hJ c φ (by
        change (Admitted.submonad ρ σ).Mem _ φ ((d ≫ e) ≫ I)
        rwa [Category.assoc]))
    have h₂ := ((below_histories _ _).mp ((fibres_relates _ _ _).mp h₁)).2.2 (𝟙 U) (d ≫ i)
    rw [Category.id_comp, Category.id_comp, pairOver_genericPrefix, Category.assoc c J] at h₂
    have h₃ : K.A.relates (entry (upTo φ ((d ≫ e) ≫ n)) (d ≫ i))
        (entry (prefixOf (X := 𝟙_ C) (𝒩 := 𝒩) (D := K.A) ((d ≫ e) ≫ x.left)) (d ≫ i)) := h₂
    rw [entry_upTo_min] at h₃
    rw [← Category.assoc, comp_lift, ← Category.assoc, comp_entry, comp_prefixOf, comp_prefixOf,
      ← Category.assoc]
    exact h₃

/-- **Admitted suprema of compatible families are componentwise.** If `y : Hist K → Hist L` is a
morphism of algebras at each stage, then `Φy : ΦHist K → ΦHist L` is a morphism of algebras. -/
def completeHom {y : Causal (𝟙_ C) 𝒩 K.A L.A}
    (hy : (historyAlgebra (𝟙_ C) 𝒩 K).IsAlgebraHom (historyAlgebra (𝟙_ C) 𝒩 L) y) :
    completeAlgebra 𝒩 K ⟶ completeAlgebra 𝒩 L :=
  homOfTerms (A := completeAlgebra 𝒩 K) (onComplete y)
    (fun T φ ψ n h => by
      have hid : ∀ ⦃W : Over (𝒩.N ⊗ 𝟙_ C)⦄ (x : W ⟶ (historyAlgebra (𝟙_ C) 𝒩 K).algebra.A.carrier),
        x ≫ (historyAlgebra (𝟙_ C) 𝒩 K).iso.hom = x := fun W x => Category.comp_id x
      rw [term_eq_valueEntry, term_eq_valueEntry]
      have k := entry_mono_of_isAlgebraHom hy (x := prefixOver φ n) (y := prefixOver ψ n)
        ((fibres_relates _ _ _).mpr ((familyPoset_relates φ ψ).mp h (𝟙 T) n |> fun k => by
          rwa [Category.id_comp, Category.id_comp] at k)) n
      rwa [hid, hid] at k)
    (fun T I n z h => by
      have hid : ∀ ⦃W : Over (𝒩.N ⊗ 𝟙_ C)⦄ (x : W ⟶ (historyAlgebra (𝟙_ C) 𝒩 K).algebra.A.carrier),
        x ≫ (historyAlgebra (𝟙_ C) 𝒩 K).iso.hom = x := fun W x => Category.comp_id x
      obtain ⟨J, hJ⟩ := exists_stageImage (Q := fibres (histories (𝟙_ C) 𝒩 K.A)) I
        (monotone_genericPrefix (K := K) n)
      have h₁ := prefixOver_sup_le I n J fun V e φ hφ => (hJ e _).mpr (Locally.here ⟨φ, by
        rwa [Category.id_comp], by
          rw [Category.id_comp, Category.id_comp]
          exact OmegaCat.refl _ _⟩)
      have k := entry_mono_of_isAlgebraHom hy h₁ n
      rw [hid, hid] at k
      rw [term_eq_valueEntry]
      refine L.A.trans k ?_
      have k₂ := entry_sup_of_isAlgebraHom hy J n z fun V e p hp => by
        obtain ⟨U, d, hd, φ, hφ, hpφ⟩ := (hJ e p).mp hp
        have : IsRegularEpi d.left := by
          have := hd
          exact isRegularEpi_left d
        refine L.A.reflect d.left ?_
        have k₁ := entry_mono_of_isAlgebraHom hy hpφ (d.left ≫ e.left ≫ n)
        rw [hid, hid] at k₁
        rw [hid, comp_entry, comp_prefixOf, ← Category.assoc d.left p.left]
        refine L.A.trans k₁ ?_
        have k₃ := h (d.left ≫ e.left) φ hφ
        rw [term_eq_valueEntry, Category.assoc, Category.assoc] at k₃
        rw [valueEntry, pairOver_genericPrefix]
        have e₁ : (d ≫ e).left ≫ n = d.left ≫ e.left ≫ n := Category.assoc _ _ _
        rw [e₁]
        exact k₃
      rwa [hid] at k₂)

theorem completeHom_arrow {y : Causal (𝟙_ C) 𝒩 K.A L.A}
    (hy : (historyAlgebra (𝟙_ C) 𝒩 K).IsAlgebraHom (historyAlgebra (𝟙_ C) 𝒩 L) y) :
    (completeHom hy).f.arrow = onComplete y := rfl

/-! ## The least-solution operator -/

section Operator

open AlgebraRecursion

variable [HasFiniteCoproducts C] {D : (Admitted.submonad ρ σ).Algebra} (b : LeastPoint D)

variable (𝒩) in
/-- The solution `y : Hist [D, D]_Σ → Hist D` of `y(x) = Hist ev (x, σ_D(y(x)))`. -/
abbrev evaluationFeedback : Causal (𝟙_ C) 𝒩 ((Admitted.submonad ρ σ).functionAlgebra D D).A D.A :=
  feedback (prepend (𝟙_ C) 𝒩 b.le)
    (historyPairMap 𝒩 (X := ((Admitted.submonad ρ σ).functionAlgebra D D).A) (D := D.A)
      (fst _ _ ≫ ((Admitted.submonad ρ σ).eval D D).f.arrow)
        (isMonotoneOver_fst ((Admitted.submonad ρ σ).eval D D).f))

/-- `y` is a morphism of algebras at each stage. -/
theorem isAlgebraHom_evaluationFeedback :
    (historyAlgebra (𝟙_ C) 𝒩 ((Admitted.submonad ρ σ).functionAlgebra D D)).IsAlgebraHom
      (historyAlgebra (𝟙_ C) 𝒩 D) (evaluationFeedback 𝒩 b) :=
  isAlgebraHom_feedback_history b.le ((Admitted.submonad ρ σ).eval D D)

variable (hN : Overt ρ σ 𝒩.N)

/-- **The least-solution operator as a composite of morphisms of algebras**
`[D, D]_Σ → ΦHist [D, D]_Σ → ΦHist D → D`: constant histories, `Φy` and `s_D`. -/
def leastOperator : (Admitted.submonad ρ σ).functionAlgebra D D ⟶ D :=
  constantHom 𝒩 ((Admitted.submonad ρ σ).functionAlgebra D D) ≫
    completeHom (isAlgebraHom_evaluationFeedback b) ≫ supremumOfHistory D hN

/-- The composite, on carriers. -/
theorem leastOperator_arrow : (leastOperator b hN).f.arrow =
    (lift (𝟙 _) (toUnit _) ≫ constantHistory (𝟙_ C) 𝒩 _) ≫
      onComplete (evaluationFeedback 𝒩 b) ≫ historySup (𝟙_ C) hN D := by
  rw [← supremumOfHistory_arrow]
  rfl

/-- **`Hist ev` realizes evaluation.** -/
theorem realizes_evaluation :
    RealizesPair (historySup (𝟙_ C) hN ((Admitted.submonad ρ σ).functionAlgebra D D))
      (historySup (𝟙_ C) hN D) (historySup (𝟙_ C) hN D)
      (historyPairMap 𝒩 (X := ((Admitted.submonad ρ σ).functionAlgebra D D).A) (D := D.A)
        (fst _ _ ≫ ((Admitted.submonad ρ σ).eval D D).f.arrow)
          (isMonotoneOver_fst ((Admitted.submonad ρ σ).eval D D).f))
      (fst _ _ ≫ ((Admitted.submonad ρ σ).eval D D).f.arrow) := by
  refine historyPairMap_realizes _ _ ?_
  rw [← historySup_product]
  exact historyMap_realizes_algebra (𝟙_ C) hN ((Admitted.submonad ρ σ).eval D D)

/-- **The composite is the operator `lfp_D` of Proposition 34.8.** -/
theorem leastOperator_eq_lfp : leastOperator b hN = lfp b hN := by
  let E := (Admitted.submonad ρ σ).functionAlgebra D D
  have sepE := (Admitted.submonad ρ σ).algebra_separated E
  have sepD := (Admitted.submonad ρ σ).algebra_separated D
  have hl := isValueDelay_prepend (Z := 𝟙_ C) b.le (historySup_isSup (𝒩 := 𝒩) hN D) sepD
  have hA := realizes_evaluation (𝒩 := 𝒩) (D := D) hN
  have hap : ∀ (f : E.A.carrier ⟶ E.A.carrier) (d : E.A.carrier ⟶ D.A.carrier)
      (z : E.A.carrier ⟶ 𝟙_ C), applyAt (X := E.A) (D := D.A)
        (fst _ _ ≫ ((Admitted.submonad ρ σ).eval D D).f.arrow) f d z =
          (Admitted.submonad ρ σ).valueAt D D f d := fun f d z => by
    rw [applyAt, lift_fst_assoc]
    exact (Admitted.submonad ρ σ).lift_eval D D f d
  let φ : E.A.carrier ⟶ Complete (𝟙_ C) 𝒩 E.A :=
    lift (𝟙 _) (toUnit _) ≫ constantHistory (𝟙_ C) 𝒩 E.A
  have hφ : φ ≫ historySup (𝟙_ C) hN E = 𝟙 _ := by
    rw [Category.assoc]
    exact constantHistory_sup (historySup_isSup hN E) sepE _ _
  have hv : φ ≫ onComplete (evaluationFeedback 𝒩 b) ≫ historySup (𝟙_ C) hN D =
      (leastOperator b hN).f.arrow := (leastOperator_arrow b hN).symm
  have h₁ := feedback_fixed hl hA φ
  rw [hap, hφ, hv] at h₁
  have h₂ := feedback_least (historySup_isSup hN E) (historySup_isSup hN D) sepE sepD hl hA φ
    (d := lfpArrow b hN) (by
      rw [hap, hφ]
      have k := lfp_fixed b hN (𝟙 E.A.carrier)
      rw [Category.id_comp] at k
      rw [k]
      exact D.A.refl _)
  rw [hv] at h₂
  have h₃ := lfp_least b hN (𝟙 E.A.carrier) (leastOperator b hN).f.arrow (by
    rw [h₁]
    exact D.A.refl _)
  rw [Category.id_comp] at h₃
  refine Monad.Algebra.Hom.ext (OmegaFunctor.ext ?_)
  exact sepD h₂ h₃

/-- **On `f` the composite computes `⋁_n f^{n+1}(⊥)`.** -/
theorem leastOperator_isChainSup : 𝒩.IsChainSup D.A (𝒩.succ ▷ _ ≫ powers 𝒩 b)
    (leastOperator b hN).f.arrow := by
  rw [leastOperator_eq_lfp]
  exact (lfpArrow_isChainSup b hN).shift (powers_increasing b)

end Operator

end Stagewise

end InverseDiagram

end EffectiveDomainTheory
