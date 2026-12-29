import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedLeast
import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryAlgebras
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedMonadAlgebras

/-!
# Stagewise algebra morphisms between histories (the text after Theorem 36.12)

Let `K` be an algebra of `JΣ`. The stages of `Hist K` are algebras, with componentwise suprema.

* `InverseDiagram.entry_stageSup_le`: the entries of a supremum are the suprema of the entries.
* `InverseDiagram.isAlgebraHom_of_entries`: a map into `Hist K` is stagewise a morphism of algebras
  when its entries preserve the suprema.
* **`Hist f` is stagewise a morphism of algebras** for a morphism `f` of algebras
  (`InverseDiagram.isAlgebraHom_historyMap`), and so is it on pairs of histories
  (`InverseDiagram.isAlgebraHom_historyPairMap`).
* **Prepending bottom is stagewise a morphism of algebras** `▷Hist K → Hist K`, by the componentwise
  calculation (`InverseDiagram.isAlgebraHom_prepend`).
* **The solution `y` of the guarded recurrence is a morphism of algebras at each stage**
  (`InverseDiagram.isAlgebraHom_feedback`), by the recurrence of Lemma 34.20.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice NumeralObject StagedAlgebra

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable {K L : (Admitted.submonad ρ σ).Algebra}

/-! ## Entries of suprema -/

/-- **The entries of a supremum of a stage of `Hist K` are the suprema of the entries.** -/
theorem entry_stageSup_le {W : Over (𝒩.N ⊗ X)} (I : W ⟶ idealFamily σ (histories X 𝒩 K.A))
    (i : W.left ⟶ 𝒩.N) (z : W.left ⟶ K.A.carrier) :
    K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
        (I ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow).left) i) z ↔
      ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W) (p : V ⟶ family (historyDiagram X 𝒩 K.A)),
        (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres (histories X 𝒩 K.A)) p (e ≫ I) →
          K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) p.left) (e.left ≫ i))
            (e.left ≫ z) := by
  have h : prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
      (I ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow).left = I.left ≫ historyJoin X 𝒩 K := by
    have e : (I ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow).left =
        I.left ≫ historySupremum (X := X) (𝒩 := 𝒩) (K := K) := rfl
    rw [e, comp_historySupremum, prefixOf_atPrefix]
  rw [h, entry_historyJoin_le]
  constructor
  · intro k V e p hp
    have hp' : InIdeal (σ := σ) (P := histories X 𝒩 K.A) p.left (e.left ≫ I.left) :=
      (inIdeal_iff (P := histories X 𝒩 K.A) p (e ≫ I)).mpr hp
    exact k e.left p.left hp'
  · intro k S e a ha
    have w : a ≫ lift (historyDiagram X 𝒩 K.A).stage (historyDiagram X 𝒩 K.A).base =
        e ≫ W.hom := by
      refine (over_ideal (σ := σ) (P := histories X 𝒩 K.A) (I := e ≫ I.left) ha.stage
        ha.base).trans ?_
      rw [Category.assoc]
      exact congrArg (e ≫ ·) (Over.w I)
    let e' : Over.mk (e ≫ W.hom) ⟶ W := Over.homMk e rfl
    let a' : Over.mk (e ≫ W.hom) ⟶ family (historyDiagram X 𝒩 K.A) := Over.homMk a w
    have ha' : (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres (histories X 𝒩 K.A)) a' (e' ≫ I) :=
      (inIdeal_iff (P := histories X 𝒩 K.A) a' (e' ≫ I)).mp ha
    exact k e' a' ha'

/-- The entries of the value of a map into `Hist K`. -/
abbrev valueEntry {A : InverseDiagram 𝒩 X} (g : A ⟶ historyDiagram X 𝒩 K.A)
    {W : Over (𝒩.N ⊗ X)} (x : W ⟶ family A) (i : W.left ⟶ 𝒩.N) : W.left ⟶ K.A.carrier :=
  entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (x.left ≫ g.arrow)) i

/-- **A map into `Hist K` whose entries preserve the suprema is stagewise a morphism of
algebras.** -/
theorem isAlgebraHom_of_entries {A : InverseDiagram 𝒩 X} (𝔸 : StagedAlgebra ρ σ A)
    (g : A ⟶ historyDiagram X 𝒩 K.A)
    (hm : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x y : W ⟶ 𝔸.algebra.A.carrier), 𝔸.algebra.A.relates x y →
      ∀ i : W.left ⟶ 𝒩.N, K.A.relates (valueEntry g (x ≫ 𝔸.iso.hom) i)
        (valueEntry g (y ≫ 𝔸.iso.hom) i))
    (hs : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (I : W ⟶ ((JSigma ρ σ _).obj 𝔸.algebra.A).carrier)
      (i : W.left ⟶ 𝒩.N) (z : W.left ⟶ K.A.carrier),
      (∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W) (p : V ⟶ 𝔸.algebra.A.carrier),
        (JSigma ρ σ _).Mem 𝔸.algebra.A p (e ≫ I) →
          K.A.relates (valueEntry g (p ≫ 𝔸.iso.hom) (e.left ≫ i)) (e.left ≫ z)) →
        K.A.relates (valueEntry g ((I ≫ 𝔸.algebra.a.arrow) ≫ 𝔸.iso.hom) i) z) :
    𝔸.IsAlgebraHom (historyAlgebra X 𝒩 K) g := by
  let φ : 𝔸.algebra.A.carrier ⟶ (historyAlgebra X 𝒩 K).algebra.A.carrier :=
    𝔸.iso.hom ≫ familyMap g ≫ (historyAlgebra X 𝒩 K).iso.inv
  have hφ : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x : W ⟶ 𝔸.algebra.A.carrier),
      (x ≫ φ).left = (x ≫ 𝔸.iso.hom).left ≫ g.arrow := fun W x => by
    have e : φ = 𝔸.iso.hom ≫ familyMap g :=
      congrArg (𝔸.iso.hom ≫ ·) (Category.comp_id (familyMap g))
    rw [e, ← Category.assoc]
    rfl
  have rel : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x y : W ⟶ (historyAlgebra X 𝒩 K).algebra.A.carrier),
      (historyAlgebra X 𝒩 K).algebra.A.relates x y ↔
        Below (histories X 𝒩 K.A) x.left y.left := fun W x y => fibres_relates _ x y
  have stage : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x y : W ⟶ (historyAlgebra X 𝒩 K).algebra.A.carrier),
      x.left ≫ (historyDiagram X 𝒩 K.A).stage = y.left ≫ (historyDiagram X 𝒩 K.A).stage ∧
        x.left ≫ (historyDiagram X 𝒩 K.A).base = y.left ≫ (historyDiagram X 𝒩 K.A).base :=
    fun W x y => ⟨(family_stage (A := historyDiagram X 𝒩 K.A) x).trans
        (family_stage (A := historyDiagram X 𝒩 K.A) y).symm,
      (family_base (A := historyDiagram X 𝒩 K.A) x).trans
        (family_base (A := historyDiagram X 𝒩 K.A) y).symm⟩
  let F : 𝔸.algebra.A ⟶ (historyAlgebra X 𝒩 K).algebra.A := OmegaFunctor.ofArrow φ
    fun W x y h => (rel _ _).mpr ((below_histories _ _).mpr ⟨(stage _ _).1, (stage _ _).2,
      fun S e i => by
        have h' := hm (W := Over.mk (e ≫ W.hom)) ((Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫ x)
          ((Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫ y) (𝔸.algebra.A.reindex _ h) i
        have k : ∀ x : W ⟶ 𝔸.algebra.A.carrier, e ≫ (x ≫ 𝔸.iso.hom).left ≫ g.arrow =
            (((Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫ x) ≫ 𝔸.iso.hom).left ≫ g.arrow :=
          fun x => by
            rw [Category.assoc]
            exact (Category.assoc _ _ _).symm
        rw [hφ, hφ, comp_prefixOf, comp_prefixOf, k, k]
        exact h'⟩)
  refine ⟨⟨F, ((JSigma ρ σ (𝒩.N ⊗ X)).preservesSup_iff F).mpr fun W I z => ?_⟩, rfl⟩
  constructor
  · intro h V e p hp
    refine (historyAlgebra X 𝒩 K).algebra.A.trans (F.map_rel
      ((JSigma ρ σ (𝒩.N ⊗ X)).le_sup 𝔸.algebra hp)) ?_
    have k := (historyAlgebra X 𝒩 K).algebra.A.reindex e h
    simpa only [Category.assoc] using k
  · intro h
    refine (rel _ _).mpr ((below_histories _ _).mpr ⟨(stage _ _).1, (stage _ _).2, fun S e i => ?_⟩)
    have k := hs (W := Over.mk (e ≫ W.hom)) ((Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫ I) i
      (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (e ≫ z.left)) i) fun V d p hp => by
        have k₁ := h (d ≫ Over.homMk e rfl) p (by rwa [Category.assoc])
        have k₂ := ((below_histories _ _).mp ((rel _ _).mp k₁)).2.2 (𝟙 _) (d.left ≫ i)
        rw [Category.id_comp, Category.id_comp] at k₂
        rw [comp_entry, comp_prefixOf, ← Category.assoc]
        have e₁ : (p ≫ F.arrow).left = (p ≫ 𝔸.iso.hom).left ≫ g.arrow := hφ p
        rw [e₁] at k₂
        exact k₂
    have e₂ : (I ≫ 𝔸.algebra.a.arrow ≫ F.arrow).left =
        ((I ≫ 𝔸.algebra.a.arrow) ≫ 𝔸.iso.hom).left ≫ g.arrow := by
      rw [← Category.assoc]
      exact hφ _
    rw [e₂, comp_prefixOf, comp_prefixOf]
    have e₃ : (((Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫ I) ≫ 𝔸.algebra.a.arrow) ≫
        𝔸.iso.hom = (Over.homMk e rfl : Over.mk (e ≫ W.hom) ⟶ W) ≫
          (I ≫ 𝔸.algebra.a.arrow) ≫ 𝔸.iso.hom := by
      simp only [Category.assoc]
    rw [valueEntry, e₃, Over.comp_left] at k
    rw [← Category.assoc e]
    exact k

/-! ## `Hist f` -/

/-- The entries of `Hist F`. -/
theorem entry_historyMap {D E : OmegaCat ρ} (F : D.carrier ⊗ X ⟶ E.carrier)
    (hF : IsMonotoneOver F) (a : T ⟶ (historyDiagram X 𝒩 D).total) (i : T ⟶ 𝒩.N) :
    entry (prefixOf (X := X) (𝒩 := 𝒩) (D := E) (a ≫ (historyMap (𝒩 := 𝒩) F hF).arrow)) i =
      lift (entry (prefixOf a) i) (a ≫ (historyDiagram X 𝒩 D).base) ≫ F := by
  have h : prefixOf (X := X) (𝒩 := 𝒩) (D := E) (a ≫ (historyMap (𝒩 := 𝒩) F hF).arrow) =
      outputs (historyMap F hF) (prefixOf a) (a ≫ (historyDiagram X 𝒩 D).base) := by
    rw [outputs, atPrefix_eta]
  rw [h, ← entry_min, outputs_len, entry_outputs (takes_cutPrefix (prefixOf a) i),
    lastOutput_historyMap, (takes_cutPrefix (prefixOf a) i).last, entry_min]

/-- The entries of the members of an ideal generate an ideal, whose supremum is the entry of the
supremum. -/
theorem exists_entryIdeal (I : T ⟶ historyIdeals X 𝒩 K) (i : T ⟶ 𝒩.N) :
    ∃ L : T ⟶ ((Admitted.submonad ρ σ).obj K.A).carrier,
      entry (I ≫ historyJoin X 𝒩 K) i = L ≫ K.a.arrow ∧ ∀ ⦃S : C⦄ (e : S ⟶ T)
        (q : S ⟶ K.A.carrier), (Admitted.submonad ρ σ).Mem K.A q (e ≫ L) ↔
          Locally S (fun U d => ∃ a : U ⟶ (historyDiagram X 𝒩 K.A).total,
            InIdeal (σ := σ) (P := histories X 𝒩 K.A) a (d ≫ e ≫ I) ∧
              K.A.relates (d ≫ q) (entry (prefixOf a) (d ≫ e ≫ i))) := by
  let f : (histories X 𝒩 K.A).carrier.total ⊗ T ⟶ K.A.carrier :=
    entry (prefixOf (X := X) (fst (historyDiagram X 𝒩 K.A).total T)) (snd _ _ ≫ i)
  have hf : ∀ ⦃S : C⦄ (a : S ⟶ (historyDiagram X 𝒩 K.A).total) (t : S ⟶ T),
      lift a t ≫ f = entry (prefixOf a) (t ≫ i) := fun S a t => by
    refine (comp_entry _ _ _).trans ?_
    rw [comp_prefixOf]
    exact congrArg₂ (fun b i => entry (prefixOf (X := X) b) i) (lift_fst a t)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) (lift_snd a t)))
  have hm : MonotoneOn (P := histories X 𝒩 K.A) f := by
    intro S t a b h
    refine (congrArg₂ K.A.relates (hf a t) (hf b t)).mpr ?_
    have k := ((below_histories a b).mp h).2.2 (𝟙 S) (t ≫ i)
    rwa [Category.id_comp, Category.id_comp] at k
  obtain ⟨L, hL⟩ := exists_image (σ := σ) (P := histories X 𝒩 K.A) I hm
  have hL' : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ K.A.carrier),
      (Admitted.submonad ρ σ).Mem K.A q (e ≫ L) ↔
        Locally S (fun U d => ∃ a : U ⟶ (historyDiagram X 𝒩 K.A).total,
          InIdeal (σ := σ) (P := histories X 𝒩 K.A) a (d ≫ e ≫ I) ∧
            K.A.relates (d ≫ q) (entry (prefixOf a) (d ≫ e ≫ i))) := fun S e q => by
    rw [hL]
    constructor
    · exact fun h => h.map fun U d ⟨a, ha, h⟩ => ⟨a, ha, by
        have k := (congrArg (K.A.relates (d ≫ q)) (hf a (d ≫ e))).mp h
        rwa [Category.assoc] at k⟩
    · exact fun h => h.map fun U d ⟨a, ha, h⟩ => ⟨a, ha,
        (congrArg (K.A.relates (d ≫ q)) (hf a (d ≫ e))).mpr (by rwa [Category.assoc])⟩
  refine ⟨L, ?_, hL'⟩
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates (entry (I ≫ historyJoin X 𝒩 K) i) z ↔
      K.A.relates (L ≫ K.a.arrow) z := fun z => by
    rw [entry_historyJoin_le, (Admitted.submonad ρ σ).algebra_sup_le K]
    constructor
    · intro h S e q hq
      obtain ⟨U, d, hd, a, ha, hqa⟩ := (hL' e q).mp hq
      have := hd
      refine K.A.reflect d (K.A.trans hqa ?_)
      have k := h (d ≫ e) a (by rwa [Category.assoc])
      rwa [Category.assoc, Category.assoc] at k
    · intro h S e a ha
      exact h e _ ((hL' e _).mpr (Locally.here ⟨a, by rwa [Category.id_comp], by
        rw [Category.id_comp, Category.id_comp]
        exact K.A.refl _⟩))
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

variable (X 𝒩) in
/-- `Hist f`, for a morphism `f` of algebras. -/
abbrev historyHom (f : K ⟶ L) : Causal X 𝒩 K.A L.A :=
  historyMap (fst _ _ ≫ f.f.arrow) (isMonotoneOver_fst f.f)

theorem entry_historyHom (f : K ⟶ L) (a : T ⟶ (historyDiagram X 𝒩 K.A).total) (i : T ⟶ 𝒩.N) :
    entry (prefixOf (X := X) (𝒩 := 𝒩) (D := L.A) (a ≫ (historyHom X 𝒩 f).arrow)) i =
      entry (prefixOf a) i ≫ f.f.arrow := by
  rw [entry_historyMap, lift_fst_assoc]

/-- **`Hist f` is stagewise a morphism of algebras.** -/
theorem isAlgebraHom_historyMap (f : K ⟶ L) :
    (historyAlgebra X 𝒩 K).IsAlgebraHom (historyAlgebra X 𝒩 L) (historyHom X 𝒩 f) := by
  have hid : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x : W ⟶ (historyAlgebra X 𝒩 K).algebra.A.carrier),
      x ≫ (historyAlgebra X 𝒩 K).iso.hom = x := fun W x => Category.comp_id x
  refine isAlgebraHom_of_entries _ _ (fun W x y h i => ?_) fun W I i z h => ?_
  · rw [hid, hid, valueEntry, valueEntry, entry_historyHom, entry_historyHom]
    have k := ((below_histories _ _).mp ((fibres_relates _ x y).mp h)).2.2 (𝟙 _) i
    rw [Category.id_comp, Category.id_comp] at k
    exact f.f.map_rel k
  · rw [hid, valueEntry, entry_historyHom]
    have e : prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
        (I ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow).left = I.left ≫ historyJoin X 𝒩 K := by
      have e : (I ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow).left =
          I.left ≫ historySupremum (X := X) (𝒩 := 𝒩) (K := K) := rfl
      rw [e, comp_historySupremum, prefixOf_atPrefix]
    rw [e]
    obtain ⟨M, hM, hM'⟩ := exists_entryIdeal I.left i
    rw [hM, Category.assoc]
    refine (((Admitted.submonad ρ σ).preservesSup_iff f.f).mp f.h M z).mpr fun U e q hq => ?_
    obtain ⟨V, d, hd, a, ha, hqa⟩ := (hM' e q).mp hq
    have := hd
    refine L.A.reflect d ?_
    have w : a ≫ lift (historyDiagram X 𝒩 K.A).stage (historyDiagram X 𝒩 K.A).base =
        (d ≫ e) ≫ W.hom := by
      refine (over_ideal (σ := σ) (P := histories X 𝒩 K.A) (I := d ≫ e ≫ I.left) ha.stage
        ha.base).trans ?_
      simp only [Category.assoc]
      exact congrArg (d ≫ e ≫ ·) (Over.w I)
    let e' : Over.mk ((d ≫ e) ≫ W.hom) ⟶ W := Over.homMk (d ≫ e) rfl
    let a' : Over.mk ((d ≫ e) ≫ W.hom) ⟶ family (historyDiagram X 𝒩 K.A) := Over.homMk a w
    have ha' : (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres (histories X 𝒩 K.A)) a' (e' ≫ I) :=
      (inIdeal_iff (P := histories X 𝒩 K.A) a' (e' ≫ I)).mp (by
        change InIdeal (σ := σ) (P := histories X 𝒩 K.A) a ((d ≫ e) ≫ I.left)
        rwa [Category.assoc])
    have k := h e' a' ha'
    rw [hid, valueEntry, entry_historyHom] at k
    have k₂ := f.f.map_rel hqa
    rw [Category.assoc] at k₂
    refine L.A.trans k₂ ?_
    have k₃ : L.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) a) ((d ≫ e) ≫ i) ≫
      f.f.arrow) ((d ≫ e) ≫ z) := k
    rwa [Category.assoc, Category.assoc] at k₃

/-! ## Histories of pairs -/

section Entries

variable {A : InverseDiagram 𝒩 X} {𝔸 : StagedAlgebra ρ σ A} {f : A ⟶ historyDiagram X 𝒩 K.A}

private theorem hom_left {h : 𝔸.algebra ⟶ (historyAlgebra X 𝒩 K).algebra}
    (hh : h.f.arrow = 𝔸.iso.hom ≫ familyMap f ≫ (historyAlgebra X 𝒩 K).iso.inv)
    {W : Over (𝒩.N ⊗ X)} (x : W ⟶ 𝔸.algebra.A.carrier) :
    (x ≫ h.f.arrow).left = (x ≫ 𝔸.iso.hom).left ≫ f.arrow := by
  have e : h.f.arrow = 𝔸.iso.hom ≫ familyMap f :=
    hh.trans (congrArg (𝔸.iso.hom ≫ ·) (Category.comp_id (familyMap f)))
  rw [e, ← Category.assoc]
  rfl

/-- The entries of a stagewise morphism of algebras increase. -/
theorem entry_mono_of_isAlgebraHom (hf : 𝔸.IsAlgebraHom (historyAlgebra X 𝒩 K) f)
    {W : Over (𝒩.N ⊗ X)} {x y : W ⟶ 𝔸.algebra.A.carrier} (hxy : 𝔸.algebra.A.relates x y)
    (i : W.left ⟶ 𝒩.N) :
    K.A.relates (valueEntry f (x ≫ 𝔸.iso.hom) i) (valueEntry f (y ≫ 𝔸.iso.hom) i) := by
  obtain ⟨h, hh⟩ := hf
  have k := ((below_histories _ _).mp ((fibres_relates _ _ _).mp (h.f.map_rel hxy))).2.2 (𝟙 _) i
  rw [Category.id_comp, Category.id_comp, hom_left hh, hom_left hh] at k
  exact k

/-- The entries of a stagewise morphism of algebras preserve the suprema. -/
theorem entry_sup_of_isAlgebraHom (hf : 𝔸.IsAlgebraHom (historyAlgebra X 𝒩 K) f)
    {W : Over (𝒩.N ⊗ X)} (I : W ⟶ ((JSigma ρ σ _).obj 𝔸.algebra.A).carrier)
    (i : W.left ⟶ 𝒩.N) (z : W.left ⟶ K.A.carrier)
    (hz : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W) (p : V ⟶ 𝔸.algebra.A.carrier),
      (JSigma ρ σ _).Mem 𝔸.algebra.A p (e ≫ I) →
        K.A.relates (valueEntry f (p ≫ 𝔸.iso.hom) (e.left ≫ i)) (e.left ≫ z)) :
    K.A.relates (valueEntry f ((I ≫ 𝔸.algebra.a.arrow) ≫ 𝔸.iso.hom) i) z := by
  obtain ⟨h, hh⟩ := hf
  have e : (I ≫ 𝔸.algebra.a.arrow) ≫ h.f.arrow =
      (I ≫ ((JSigma ρ σ _).map h.f).arrow) ≫ (historyAlgebra X 𝒩 K).algebra.a.arrow := by
    have k := congrArg (fun g => I ≫ g.arrow) h.h
    refine ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact k.symm
  have k := (entry_stageSup_le (I ≫ ((JSigma ρ σ _).map h.f).arrow) i z).mpr fun V d p hp => by
    rw [← Category.assoc] at hp
    obtain ⟨U, c, hc, q, hq, hpq⟩ := ((JSigma ρ σ _).mem_map h.f (d ≫ I) p).mp hp
    have : IsRegularEpi c.left := by
      have := hc
      exact isRegularEpi_left c
    refine K.A.reflect c.left ?_
    have k₁ := ((below_histories _ _).mp ((fibres_relates _ _ _).mp hpq)).2.2 (𝟙 _)
      (c.left ≫ d.left ≫ i)
    rw [Category.id_comp, Category.id_comp, hom_left hh] at k₁
    rw [comp_entry, comp_prefixOf]
    refine K.A.trans k₁ ?_
    have k₂ := hz (c ≫ d) q (by rwa [Category.assoc])
    rw [Over.comp_left, Category.assoc, Category.assoc] at k₂
    exact k₂
  rw [← e, hom_left hh] at k
  exact k

end Entries

/-- The entries of a history of pairs. -/
theorem entry_pairHistory {D E : OmegaCat ρ}
    (a : T ⟶ (historyDiagram X 𝒩 D ⊗ historyDiagram X 𝒩 E).total) (i : T ⟶ 𝒩.N) :
    entry (prefixOf (X := X) (𝒩 := 𝒩) (D := D.product E) (a ≫ (pairHistory X 𝒩 D E).arrow)) i =
      lift (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := D)
          (a ≫ (fst (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 E)).arrow)) i)
        (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := E)
          (a ≫ (snd (historyDiagram X 𝒩 D) (historyDiagram X 𝒩 E)).arrow)) i) := by
  have h₁ := entry_historyMap (𝒩 := 𝒩) (fst (D.product E).carrier X ≫ (D.first E).arrow)
    (isMonotoneOver_fst _) (a ≫ (pairHistory X 𝒩 D E).arrow) i
  have h₂ := entry_historyMap (𝒩 := 𝒩) (fst (D.product E).carrier X ≫ (D.second E).arrow)
    (isMonotoneOver_fst _) (a ≫ (pairHistory X 𝒩 D E).arrow) i
  rw [lift_fst_assoc, Category.assoc] at h₁ h₂
  have e₁ := congrArg InverseDiagram.Hom.arrow (pairHistory_first (Z := X) (𝒩 := 𝒩) (D := D)
    (E := E))
  have e₂ := congrArg InverseDiagram.Hom.arrow (pairHistory_second (Z := X) (𝒩 := 𝒩) (D := D)
    (E := E))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, ← e₁]
    exact h₁.symm
  · rw [lift_snd, ← e₂]
    exact h₂.symm

variable (X 𝒩 K L) in
/-- **Reading a pair of histories as a history of pairs is stagewise a morphism of algebras.** -/
theorem isAlgebraHom_pairHistory :
    ((historyAlgebra X 𝒩 K).prod (historyAlgebra X 𝒩 L)).IsAlgebraHom
      (historyAlgebra X 𝒩 ((Admitted.submonad ρ σ).productAlgebra K L))
        (pairHistory X 𝒩 K.A L.A) := by
  have h₁ := isAlgebraHom_fst (historyAlgebra X 𝒩 K) (historyAlgebra X 𝒩 L)
  have h₂ := isAlgebraHom_snd (historyAlgebra X 𝒩 K) (historyAlgebra X 𝒩 L)
  refine isAlgebraHom_of_entries _ _ (fun W x y h i => ?_) fun W I i z h => ?_
  · refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
    · rw [valueEntry, valueEntry, entry_pairHistory, entry_pairHistory, lift_fst, lift_fst]
      exact entry_mono_of_isAlgebraHom h₁ h i
    · rw [valueEntry, valueEntry, entry_pairHistory, entry_pairHistory, lift_snd, lift_snd]
      exact entry_mono_of_isAlgebraHom h₂ h i
  · refine (OmegaCat.product_relates _ _).mpr ⟨?_, ?_⟩
    · rw [valueEntry, entry_pairHistory, lift_fst]
      refine entry_sup_of_isAlgebraHom h₁ I i _ fun V e p hp => ?_
      have k := ((OmegaCat.product_relates _ _).mp (h e p hp)).1
      rw [valueEntry, entry_pairHistory, lift_fst, Category.assoc] at k
      exact k
    · rw [valueEntry, entry_pairHistory, lift_snd]
      refine entry_sup_of_isAlgebraHom h₂ I i _ fun V e p hp => ?_
      have k := ((OmegaCat.product_relates _ _).mp (h e p hp)).2
      rw [valueEntry, entry_pairHistory, lift_snd, Category.assoc] at k
      exact k

/-- **`Hist f` on pairs of histories is stagewise a morphism of algebras.** -/
theorem isAlgebraHom_historyPairMap (f : (Admitted.submonad ρ σ).productAlgebra K L ⟶ L) :
    ((historyAlgebra X 𝒩 K).prod (historyAlgebra X 𝒩 L)).IsAlgebraHom (historyAlgebra X 𝒩 L)
      (historyPairMap 𝒩 (X := K.A) (D := L.A) (fst _ _ ≫ f.f.arrow) (isMonotoneOver_fst f.f)) :=
  (isAlgebraHom_pairHistory X 𝒩 K L).comp (isAlgebraHom_historyMap f)

/-! ## Prepending bottom -/

section Prepend

variable [HasFiniteCoproducts C] {b : 𝟙_ C ⟶ K.A.carrier}
variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.A.carrier), K.A.relates (toUnit T ≫ b) a)

/-- The entry `(σ_K(x))_0` is `⊥`. -/
theorem entry_prepend_zero (a : T ⟶ (later ρ (historyDiagram X 𝒩 K.A)).total) :
    entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (a ≫ (prepend X 𝒩 hb).arrow)) (𝒩.zeroAt T) =
      toUnit T ≫ b := by
  change headOf (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (a ≫ (prepend X 𝒩 hb).arrow)) = _
  refine 𝒩.hom_ext_on ρ (a ≫ (later ρ (historyDiagram X 𝒩 K.A)).stage) (fun S e he => ?_)
    (fun S e k he => ?_)
  · have l := later_zero ρ (w := e ≫ a) ((Category.assoc _ _ _).trans he)
    rw [comp_headOf, comp_prefixOf, ← Category.assoc, l, prepend_zero, prefixOf_atPrefix,
      single_head, ← Category.assoc, toUnit_unique (e ≫ toUnit T) (toUnit S)]
  · obtain ⟨c, hc, -⟩ := later_succ ρ (w := e ≫ a) ((Category.assoc _ _ _).trans he)
    rw [comp_headOf, comp_prefixOf, ← Category.assoc, hc, prepend_succ, prefixOf_atPrefix,
      consLeast_head, ← Category.assoc, toUnit_unique (e ≫ toUnit T) (toUnit S)]

/-- **The entry `(σ_K(x))_{i+1}` is the entry `x_i` of the component of `x`.** -/
theorem entry_prepend_succ {V : Over (𝒩.N ⊗ X)}
    (x : (push (shiftMap X 𝒩)).obj V ⟶ family (later ρ (historyDiagram X 𝒩 K.A)))
    (i : V.left ⟶ 𝒩.N) :
    entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (x.left ≫ (prepend X 𝒩 hb).arrow))
        (i ≫ 𝒩.succ) =
      entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
        (value (historyAlgebra X 𝒩 K).evalAt x).left) i := by
  obtain ⟨c, hc⟩ : ∃ c : V.left ⟶ (historyDiagram X 𝒩 K.A).total,
    c = (value (historyAlgebra X 𝒩 K).evalAt x).left := ⟨_, rfl⟩
  have e : c ≫ laterSucc ρ (historyDiagram X 𝒩 K.A) = x.left := by
    rw [hc, ← component_left ρ x, ← (historyAlgebra X 𝒩 K).value_evalAt x]
    exact congrArg (fun t : V ⟶ family (historyDiagram X 𝒩 K.A) => t.left ≫ laterSucc ρ _)
      (Category.comp_id (value (historyAlgebra X 𝒩 K).evalAt x)).symm
  rw [← e, prepend_succ, prefixOf_atPrefix, consLeast_succ]
  exact congrArg (fun t => entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) t) i) hc

omit hb in
/-- The entries of the components of a supremum of a stage of `▷Hist K`. -/
theorem entry_laterSup_le {V W : Over (𝒩.N ⊗ X)} (g : (push (shiftMap X 𝒩)).obj V ⟶ W)
    (I : W ⟶ ((JSigma ρ σ _).obj (historyAlgebra X 𝒩 K).laterAlgebra.A).carrier)
    (j : V.left ⟶ 𝒩.N) (z : V.left ⟶ K.A.carrier)
    (hz : ∀ ⦃U : Over (𝒩.N ⊗ X)⦄ (e : U ⟶ V)
      (p : (push (shiftMap X 𝒩)).obj U ⟶ (historyAlgebra X 𝒩 K).laterAlgebra.A.carrier),
      (JSigma ρ σ _).Mem (historyAlgebra X 𝒩 K).laterAlgebra.A p
        ((push (shiftMap X 𝒩)).map e ≫ g ≫ I) →
        K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
          (value (historyAlgebra X 𝒩 K).evalAt p).left) (e.left ≫ j)) (e.left ≫ z)) :
    K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
      (value (historyAlgebra X 𝒩 K).evalAt
        (g ≫ I ≫ (historyAlgebra X 𝒩 K).laterAlgebra.a.arrow)).left) j) z := by
  let J : V ⟶ ((JSigma ρ σ _).obj
      (omegaObj (shiftMap X 𝒩) (historyAlgebra X 𝒩 K).laterAlgebra.A)).carrier :=
    ofS (g ≫ I) ≫
      (admittedOmegaIso σ (shiftMap X 𝒩) (historyAlgebra X 𝒩 K).laterAlgebra.A).hom.arrow
  let φ : omegaObj (shiftMap X 𝒩) (historyAlgebra X 𝒩 K).laterAlgebra.A ⟶
      fibres (histories X 𝒩 K.A) := evalFunctor (historyAlgebra X 𝒩 K).evalAt
  refine (iff_of_eq (congrArg (fun t : V ⟶ family (historyDiagram X 𝒩 K.A) =>
    K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) t.left) j) z)
      (value_laterSup (𝔸 := historyAlgebra X 𝒩 K) g I))).mpr ?_
  refine (entry_stageSup_le (J ≫ ((JSigma ρ σ _).map φ).arrow) j _).mpr fun U e p hp => ?_
  rw [← Category.assoc] at hp
  obtain ⟨U', c, hc, q, hq, hpq⟩ := ((JSigma ρ σ _).mem_map φ (e ≫ J) p).mp hp
  have : IsRegularEpi c.left := by
    have := hc
    exact isRegularEpi_left c
  refine K.A.reflect c.left ?_
  have hq₁ : (JSigma ρ σ _).Mem (omegaObj (shiftMap X 𝒩) (historyAlgebra X 𝒩 K).laterAlgebra.A) q
      (((c ≫ e) ≫ ofS (g ≫ I)) ≫
        (admittedOmegaIso σ (shiftMap X 𝒩) (historyAlgebra X 𝒩 K).laterAlgebra.A).hom.arrow) := by
    rw [Category.assoc, Category.assoc]
    exact hq
  have hq' := (mem_admittedOmegaIso (historyAlgebra X 𝒩 K).laterAlgebra.A q
    ((c ≫ e) ≫ ofS (g ≫ I))).mp hq₁
  rw [toS_comp, toS_ofS] at hq'
  have k := hz (c ≫ e) (toS q) hq'
  have k₁ := ((below_histories _ _).mp ((fibres_relates _ _ _).mp hpq)).2.2 (𝟙 _)
    (c.left ≫ e.left ≫ j)
  rw [Category.id_comp, Category.id_comp] at k₁
  rw [comp_entry, comp_prefixOf]
  refine K.A.trans k₁ ?_
  rw [value_toS] at k
  have k₂ : K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A) (q ≫ φ.arrow).left)
      ((c.left ≫ e.left) ≫ j)) ((c.left ≫ e.left) ≫ z) := k
  rwa [Category.assoc, Category.assoc] at k₂

variable (X 𝒩) in
/-- **Prepending bottom is stagewise a morphism of algebras** `▷Hist K → Hist K`, by the
componentwise calculation. -/
theorem isAlgebraHom_prepend :
    (historyAlgebra X 𝒩 K).later.IsAlgebraHom (historyAlgebra X 𝒩 K) (prepend X 𝒩 hb) := by
  have hid : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x : W ⟶ (historyAlgebra X 𝒩 K).later.algebra.A.carrier),
      x ≫ (historyAlgebra X 𝒩 K).later.iso.hom = x := fun W x => Category.comp_id x
  -- reduction to the entries at successors over successor stages
  have red : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (x : W ⟶ family (later ρ (historyDiagram X 𝒩 K.A)))
      (i : W.left ⟶ 𝒩.N) (z : W.left ⟶ K.A.carrier),
      (∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (g : (push (shiftMap X 𝒩)).obj V ⟶ W) (j : V.left ⟶ 𝒩.N),
        g.left ≫ i = j ≫ 𝒩.succ →
          K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
            (value (historyAlgebra X 𝒩 K).evalAt (g ≫ x)).left) j) (g.left ≫ z)) →
      K.A.relates (valueEntry (prepend X 𝒩 hb) x i) z := by
    intro W x i z h
    refine relates_of_cases (𝒩 := 𝒩) K.A i (fun S e he => ?_) fun S e j he => ?_
    · rw [comp_entry, comp_prefixOf, ← Category.assoc, he, entry_prepend_zero]
      exact hb _
    · refine relates_of_cases (𝒩 := 𝒩) K.A (e ≫ W.hom ≫ fst _ _) (fun U d hd => ?_)
        fun U d k hd => ?_
      · -- over stage zero the prefix is `⟨⊥⟩`
        have hs : (d ≫ e ≫ x.left) ≫ (later ρ (historyDiagram X 𝒩 K.A)).stage = 𝒩.zeroAt U := by
          rw [Category.assoc, Category.assoc, family_stage, hd]
        have l := later_zero ρ hs
        rw [comp_entry, comp_entry, comp_prefixOf, comp_prefixOf, ← entry_min]
        have hl : prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
            (d ≫ e ≫ x.left ≫ (prepend X 𝒩 hb).arrow) ≫ 𝒩.len K.A = 𝒩.zeroAt U := by
          rw [prefixOf_len, ← hs]
          simp only [Category.assoc, (prepend X 𝒩 hb).stage]
        rw [hl, 𝒩.min_of_ge ρ (𝒩.zero_le _)]
        have k := entry_prepend_zero hb (d ≫ e ≫ x.left)
        simp only [Category.assoc] at k
        rw [k]
        exact hb _
      · have hk : (d ≫ e) ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ := by rw [Category.assoc, hd]
        have h' := h (succElt (d ≫ e) k hk) (d ≫ j) (by
          rw [succElt_left]
          simp only [Category.assoc, he])
        rw [← entry_prepend_succ hb] at h'
        have h₁ : K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
            (((d ≫ e) ≫ x.left) ≫ (prepend X 𝒩 hb).arrow)) ((d ≫ j) ≫ 𝒩.succ))
              ((d ≫ e) ≫ z) := h'
        rw [Category.assoc d j, ← he] at h₁
        rw [comp_entry, comp_entry, comp_prefixOf, comp_prefixOf]
        simpa only [Category.assoc] using h₁
  refine isAlgebraHom_of_entries _ _ (fun W x y h i => ?_) fun W I i z h => ?_
  · rw [hid, hid]
    refine red x i _ fun V g j hj => ?_
    have k := ((below_histories _ _).mp ((fibres_relates _ _ _).mp
      ((later_relates x y).mp h g))).2.2 (𝟙 _) j
    rw [Category.id_comp, Category.id_comp, ← entry_prepend_succ hb (g ≫ y), Over.comp_left, ← hj,
      Category.assoc] at k
    rw [valueEntry, comp_entry, comp_prefixOf]
    exact k
  · rw [hid]
    refine red _ i z fun V g j hj => ?_
    refine entry_laterSup_le g I j _ fun U e p hp => ?_
    have k := h ((push (shiftMap X 𝒩)).map e ≫ g) p (by rwa [Category.assoc])
    rw [hid, valueEntry] at k
    have k₁ : K.A.relates (entry (prefixOf (X := X) (𝒩 := 𝒩) (D := K.A)
        (p.left ≫ (prepend X 𝒩 hb).arrow)) ((e.left ≫ g.left) ≫ i)) ((e.left ≫ g.left) ≫ z) := k
    rwa [Category.assoc, hj, ← Category.assoc, entry_prepend_succ hb, Category.assoc] at k₁

end Prepend

/-! ## The guarded recurrence -/

section Feedback

variable [HasFiniteCoproducts C]
variable {l : later ρ (historyDiagram X 𝒩 L.A) ⟶ historyDiagram X 𝒩 L.A}
variable {A : historyDiagram X 𝒩 K.A ⊗ historyDiagram X 𝒩 L.A ⟶ historyDiagram X 𝒩 L.A}

/-- **The solution of `y = A(x, L(y))` is a morphism of algebras at each stage**, when the delay `λ`
and `A` are. -/
theorem isAlgebraHom_feedback
    (hl : (historyAlgebra X 𝒩 L).later.IsAlgebraHom (historyAlgebra X 𝒩 L) l)
    (hA : ((historyAlgebra X 𝒩 K).prod (historyAlgebra X 𝒩 L)).IsAlgebraHom
      (historyAlgebra X 𝒩 L) A) :
    (historyAlgebra X 𝒩 K).IsAlgebraHom (historyAlgebra X 𝒩 L) (feedback l A) := by
  refine isAlgebraHom_sharp (𝕎 := historyAlgebra X 𝒩 K) (𝔸 := historyAlgebra X 𝒩 L) ?_
  have e : historyDiagram X 𝒩 K.A ◁ l = CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ l) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd]
  rw [e]
  exact (IsAlgebraHom.lift (isAlgebraHom_fst _ _) ((isAlgebraHom_snd _ _).comp hl)).comp hA

/-- **For `A = Hist f` and `λ = σ`, the solution is a morphism of algebras at each stage.** -/
theorem isAlgebraHom_feedback_history {b : 𝟙_ C ⟶ L.A.carrier}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ L.A.carrier), L.A.relates (toUnit T ≫ b) a)
    (f : (Admitted.submonad ρ σ).productAlgebra K L ⟶ L) :
    (historyAlgebra X 𝒩 K).IsAlgebraHom (historyAlgebra X 𝒩 L) (feedback (prepend X 𝒩 hb)
      (historyPairMap 𝒩 (X := K.A) (D := L.A) (fst _ _ ≫ f.f.arrow) (isMonotoneOver_fst f.f))) :=
  isAlgebraHom_feedback (isAlgebraHom_prepend X 𝒩 hb) (isAlgebraHom_historyPairMap f)

end Feedback

end InverseDiagram

end EffectiveDomainTheory
