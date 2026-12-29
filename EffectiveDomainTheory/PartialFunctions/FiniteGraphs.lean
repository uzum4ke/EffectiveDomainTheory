import EffectiveDomainTheory.Foundations.FiniteOvertness
import EffectiveDomainTheory.DomainTheory.SemidecidableBases

/-!
# Finite partial graphs (§30)

§30 starts from "the object `G` of finite partial graphs from `N` to `N`". The manuscript
represents a graph by a sorted list of pairs and notes that "membership, inclusion,
compatibility, and compatible union are decidable", that `G` is overt and that its inclusion
order is `Σ`-classified. Here the same object is described directly:

* `G` is the subobject of finite subsets of `N × N` (`FinitePower.finite`) cut out by
  functionality, `∀p, q ∈ A [p₁ = q₁ ⇒ p₂ = q₂]` (`FiniteGraph.functional`,
  `FiniteGraph.factors_functional`), ordered by inclusion (`FiniteGraph.obj`,
  `FiniteGraph.relates_iff`).
* Equality on `N × N` is decidable (`FinitePower.decidable_eq_tensor`). Functionality is
  therefore a bounded universal formula over decidable matrices, hence decidable
  (`FiniteGraph.isDecidable_functional`), and so `Σ`-classified when `⊥ ∈ Σ`.
* **`G` is a semidecidable basis** (`FiniteGraph.isSemidecidableBasis`): it is overt, since it is a
  `Σ`-subobject of the finite subsets of the overt object `N × N` (`FinitePower.overt`), and
  its inclusion order is decidable (`FinitePower.isDecidable_matrix`).
* Graphs are built from codes (`FiniteGraph.ofCode`): the empty graph
  (`FiniteGraph.empty`), singleton graphs (`FiniteGraph.single`), and the union of two
  graphs below a common functional relation (`FiniteGraph.unionBelow`). The union of finite
  subsets is finite (`FinitePower.union_finite`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T X Y : C}

namespace FinitePower

/-! ## Decidable equality on products -/

/-- Equality on `X × Y` is decidable when it is on `X` and on `Y`. -/
theorem decidable_eq_tensor
    (hX : ∀ ⦃T : C⦄ (a b : T ⟶ X),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 X))))
    (hY : ∀ ⦃T : C⦄ (a b : T ⟶ Y),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 Y)))) :
    ∀ ⦃T : C⦄ (a b : T ⟶ X ⊗ Y),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 (X ⊗ Y)))) := by
  intro T a b
  have e : lift a b ≫ Truth.name ρ (graph (𝟙 (X ⊗ Y))) =
      lift (lift (a ≫ fst _ _) (b ≫ fst _ _) ≫ Truth.name ρ (graph (𝟙 X)))
        (lift (a ≫ snd _ _) (b ≫ snd _ _) ≫ Truth.name ρ (graph (𝟙 Y))) ≫ Truth.tensor ρ := by
    apply Truth.ext (ρ := ρ)
    intro S e
    have l : Truth.Holds ρ (e ≫ lift a b ≫ Truth.name ρ (graph (𝟙 (X ⊗ Y)))) ↔
        e ≫ a = e ≫ b := by
      rw [← Category.assoc, Truth.holds_name, comp_lift, factors_graph_id]
    have r : Truth.Holds ρ (e ≫
        lift (lift (a ≫ fst _ _) (b ≫ fst _ _) ≫ Truth.name ρ (graph (𝟙 X)))
          (lift (a ≫ snd _ _) (b ≫ snd _ _) ≫ Truth.name ρ (graph (𝟙 Y))) ≫ Truth.tensor ρ) ↔
        e ≫ a ≫ fst _ _ = e ≫ b ≫ fst _ _ ∧ e ≫ a ≫ snd _ _ = e ≫ b ≫ snd _ _ := by
      rw [← Category.assoc, comp_lift, Truth.holds_tensor, ← Category.assoc, Truth.holds_name,
        ← Category.assoc, Truth.holds_name, comp_lift, comp_lift, factors_graph_id,
        factors_graph_id]
    rw [l, r]
    constructor
    · intro h
      exact ⟨by rw [← Category.assoc, h, Category.assoc],
        by rw [← Category.assoc, h, Category.assoc]⟩
    · rintro ⟨h₁, h₂⟩
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc] using h₁
      · simpa only [Category.assoc] using h₂
  rw [e]
  exact Truth.decidable_tensor (hX _ _) (hY _ _)

/-! ## Union of codes -/

/-- `y ∈ A`, in the context `(A, B)`. -/
private abbrev memFst (ρ : SubobjectRepresentableBy Ω) (X : C) :
    Subobject (X ⊗ (Power (Ω := Ω) X ⊗ Power (Ω := Ω) X)) :=
  pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Family.universal ρ X)

/-- `y ∈ B`, in the context `(A, B)`. -/
private abbrev memSnd (ρ : SubobjectRepresentableBy Ω) (X : C) :
    Subobject (X ⊗ (Power (Ω := Ω) X ⊗ Power (Ω := Ω) X)) :=
  pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Family.universal ρ X)

variable (ρ X) in
/-- `A ∪ B`, the code of `y ∈ A ∨ y ∈ B`. -/
def union : Power (Ω := Ω) X ⊗ Power (Ω := Ω) X ⟶ Power (Ω := Ω) X :=
  classify ρ (Truth.disj ρ (memFst ρ X) (memSnd ρ X))

private theorem factors_memFst (y : T ⟶ X) (A B : T ⟶ Power (Ω := Ω) X) :
    (memFst ρ X).Factors (lift y (lift A B)) ↔ Mem ρ y A := by
  simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc]

private theorem factors_memSnd (y : T ⟶ X) (A B : T ⟶ Power (Ω := Ω) X) :
    (memSnd ρ X).Factors (lift y (lift A B)) ↔ Mem ρ y B := by
  simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]

theorem comp_union (e : S ⟶ T) (A B : T ⟶ Power (Ω := Ω) X) :
    e ≫ lift A B ≫ union ρ X = lift (e ≫ A) (e ≫ B) ≫ union ρ X := by
  rw [← Category.assoc, comp_lift]

theorem mem_union_left {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} (B : T ⟶ Power (Ω := Ω) X)
    (h : Mem ρ y A) : Mem ρ y (lift A B ≫ union ρ X) := by
  rw [union, mem_classify]
  exact Truth.disj_inl _ ((factors_memFst y A B).mpr h)

theorem mem_union_right {y : T ⟶ X} (A : T ⟶ Power (Ω := Ω) X) {B : T ⟶ Power (Ω := Ω) X}
    (h : Mem ρ y B) : Mem ρ y (lift A B ≫ union ρ X) := by
  rw [union, mem_classify]
  exact Truth.disj_inr _ ((factors_memSnd y A B).mpr h)

/-- Elimination of `y ∈ A ∪ B` into a predicate on the context. -/
theorem mem_union_cases {y : T ⟶ X} {A B : T ⟶ Power (Ω := Ω) X}
    (h : Mem ρ y (lift A B ≫ union ρ X)) (R : Subobject T)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → R.Factors e)
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ B) → R.Factors e) : R.Factors (𝟙 T) := by
  rw [union, mem_classify] at h
  exact Truth.disj_elim h R
    (fun S e he => h1 e ((factors_memFst (e ≫ y) (e ≫ A) (e ≫ B)).mp (by
      rwa [comp_lift, comp_lift] at he)))
    (fun S e he => h2 e ((factors_memSnd (e ≫ y) (e ≫ A) (e ≫ B)).mp (by
      rwa [comp_lift, comp_lift] at he)))

private theorem factors_memPull (y : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) (d : S ⟶ T) :
    (pull (lift y A) (Family.universal ρ X)).Factors d ↔ Mem ρ (d ≫ y) (d ≫ A) := by
  rw [holds_pull, comp_lift]

private theorem mem_of_pull {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X}
    (h : (pull (lift y A) (Family.universal ρ X)).Factors (𝟙 T)) : Mem ρ y A := by
  simpa only [Category.id_comp] using (factors_memPull y A (𝟙 T)).mp h

/-- `A ∪ ∅ = A`. -/
theorem union_empty (A : T ⟶ Power (Ω := Ω) X) :
    lift A (toUnit T ≫ empty ρ X) ≫ union ρ X = A := by
  refine ext (ρ := ρ) fun S e y => ?_
  rw [comp_union]
  constructor
  · intro h
    exact mem_of_pull (mem_union_cases h _
      (fun S' d hd => (factors_memPull _ _ _).mpr hd)
      (fun S' d hd => ((mem_empty (d ≫ y) (d ≫ e ≫ toUnit T)).mp (by
        simpa only [Category.assoc] using hd)).factors _ _))
  · exact mem_union_left _

/-- `A ∪ (B ∪ {x}) = (A ∪ B) ∪ {x}`. -/
theorem union_adjoin (A B : T ⟶ Power (Ω := Ω) X) (x : T ⟶ X) :
    lift A (lift B x ≫ adjoin ρ X) ≫ union ρ X = lift (lift A B ≫ union ρ X) x ≫ adjoin ρ X := by
  refine ext (ρ := ρ) fun S e y => ?_
  simp only [comp_union, comp_adjoin]
  constructor
  · intro h
    refine mem_of_pull (mem_union_cases h _ (fun S' d hd => ?_) (fun S' d hd => ?_))
    · simp only [factors_memPull, comp_adjoin, comp_union]
      exact mem_adjoin_of_mem _ (mem_union_left _ hd)
    · rw [factors_memPull]
      rw [comp_adjoin] at hd
      refine mem_of_pull (mem_adjoin_cases hd _ (fun S'' d' hd' => ?_) (fun S'' d' hd' => ?_))
      · simp only [factors_memPull, comp_adjoin, comp_union]
        exact mem_adjoin_of_mem _ (mem_union_right _ hd')
      · simp only [factors_memPull, comp_adjoin, comp_union]
        rw [hd']
        exact mem_adjoin_self _ _
  · intro h
    refine mem_of_pull (mem_adjoin_cases h _ (fun S' d hd => ?_) (fun S' d hd => ?_))
    · rw [factors_memPull]
      rw [comp_union] at hd
      refine mem_of_pull (mem_union_cases hd _ (fun S'' d' hd' => ?_) (fun S'' d' hd' => ?_))
      · simp only [factors_memPull, comp_union]
        exact mem_union_left _ hd'
      · simp only [factors_memPull, comp_union, comp_adjoin]
        exact mem_union_right _ (mem_adjoin_of_mem _ hd')
    · simp only [factors_memPull, comp_union, comp_adjoin]
      rw [hd]
      exact mem_union_right _ (mem_adjoin_self _ _)

variable (𝒩 : NumeralObject C)

/-- The union of two finite subsets is finite. -/
theorem union_finite {A B : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A)
    (hB : (finite ρ X 𝒩).Factors B) : (finite ρ X 𝒩).Factors (lift A B ≫ union ρ X) := by
  let R : Subobject (Power (Ω := Ω) X ⊗ (finite ρ X 𝒩 : C)) :=
    pull (lift (snd _ _ ≫ (finite ρ X 𝒩).arrow) (fst _ _) ≫ union ρ X) (finite ρ X 𝒩)
  have hR : ∀ {T : C} (B : T ⟶ Power (Ω := Ω) X) (a : T ⟶ (finite ρ X 𝒩 : C)),
      R.Factors (lift B a) ↔ (finite ρ X 𝒩).Factors (lift (a ≫ (finite ρ X 𝒩).arrow) B ≫
        union ρ X) := by
    intro T B a
    rw [holds_pull, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst]
  have k := induction 𝒩 R
    (fun T a => (hR _ a).mpr (by
      rw [union_empty]
      exact Subobject.factors_comp_arrow a))
    (fun T B x a _ h => (hR _ a).mpr (by
      rw [union_adjoin]
      exact adjoin_finite 𝒩 ((hR B a).mp h) x))
    hB ((finite ρ X 𝒩).factorThru A hA)
  rw [hR, Subobject.factorThru_arrow] at k
  exact k

end FinitePower

/-! ## Finite partial graphs -/

namespace FiniteGraph

open FinitePower

variable (𝒩 : NumeralObject C)

/-- Equality on `N` is decidable. -/
theorem decidable_eqN : ∀ ⦃T : C⦄ (a b : T ⟶ 𝒩.N),
    (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 𝒩.N))) :=
  fun _ a b => 𝒩.decidable_eq a b

/-- Equality on `N × N` is decidable. -/
theorem decidable_eqPair : ∀ ⦃T : C⦄ (a b : T ⟶ 𝒩.N ⊗ 𝒩.N),
    (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 (𝒩.N ⊗ 𝒩.N)))) :=
  decidable_eq_tensor (decidable_eqN 𝒩) (decidable_eqN 𝒩)

theorem isDecidable_eqN : Truth.IsDecidable ρ (graph (𝟙 𝒩.N)) := by
  have h := decidable_eqN (ρ := ρ) 𝒩 (fst 𝒩.N 𝒩.N) (snd 𝒩.N 𝒩.N)
  rwa [lift_fst_snd, Category.id_comp] at h

variable (ρ) in
/-- The finite subsets of `N × N`, as an object. -/
abbrev Codes : C := (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩 : C)

variable (ρ) in
/-- A code `A` of a subset of `N × N` is *functional* when `p, q ∈ A` and `q₁ = p₁` give
`q₂ = p₂`, in every context. -/
def IsFunctional (A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (p q : S ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ p (e ≫ A) → Mem ρ q (e ≫ A) →
    q ≫ fst _ _ = p ≫ fst _ _ → q ≫ snd _ _ = p ≫ snd _ _

theorem IsFunctional.reindex {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (h : IsFunctional ρ 𝒩 A)
    (d : S ⟶ T) : IsFunctional ρ 𝒩 (d ≫ A) := fun _ e p q hp hq =>
  h (e ≫ d) p q (by rwa [Category.assoc]) (by rwa [Category.assoc])

theorem IsFunctional.mono {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hB : IsFunctional ρ 𝒩 B)
    (hAB : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ p (e ≫ A) → Mem ρ p (e ≫ B)) :
    IsFunctional ρ 𝒩 A := fun _ e p q hp hq => hB e p q (hAB e p hp) (hAB e q hq)

/-- `q₁ = p₁ ⇒ q₂ = p₂`, in the variables `(q, p)`. -/
private abbrev agree (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (𝒩.N ⊗ 𝒩.N)) :=
  implies ρ (pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) (graph (𝟙 𝒩.N)))
    (pull (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) (graph (𝟙 𝒩.N)))

/-- `∀q ∈ a. agree(q, p)`, in the variables `(p, a)`, for `a` a finite code. -/
private abbrev agreeAll (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Codes ρ 𝒩) :=
  pull (lift (snd _ _ ≫ (finite ρ _ 𝒩).arrow) (fst _ _)) (forallMem ρ (agree ρ 𝒩))

variable (ρ) in
/-- Functionality, `∀p, q ∈ a [q₁ = p₁ ⇒ q₂ = p₂]`, as a subobject of the finite codes. -/
def functional : Subobject (Codes ρ 𝒩) :=
  pull (lift (finite ρ _ 𝒩).arrow (𝟙 _)) (forallMem ρ (agreeAll ρ 𝒩))

private theorem factors_agree (q p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    (agree ρ 𝒩).Factors (lift q p) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
      e ≫ q ≫ fst _ _ = e ≫ p ≫ fst _ _ → e ≫ q ≫ snd _ _ = e ≫ p ≫ snd _ _ := by
  simp only [holds_implies, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc,
    factors_graph_id, Category.assoc]

theorem factors_functional (a : T ⟶ Codes ρ 𝒩) :
    (functional ρ 𝒩).Factors a ↔ IsFunctional ρ 𝒩 (a ≫ (finite ρ _ 𝒩).arrow) := by
  rw [functional, holds_pull, comp_lift, Category.comp_id, holds_forallMem]
  simp only [holds_pull, comp_lift, lift_snd_assoc, lift_fst, holds_forallMem, factors_agree,
    Category.assoc]
  constructor
  · intro h S e p q hp hq hpq
    have k := h e p hp (𝟙 S) q (by rwa [Category.id_comp]) (𝟙 S)
      (by simpa only [Category.id_comp] using hpq)
    simpa only [Category.id_comp] using k
  · intro h S e p hp S' e' q hq S'' e'' hpq
    have k := h (e'' ≫ e' ≫ e) (e'' ≫ e' ≫ p) (e'' ≫ q)
      (by simpa only [Category.assoc] using (hp.reindex (e'' ≫ e')))
      (by simpa only [Category.assoc] using hq.reindex e'')
      (by simpa only [Category.assoc] using hpq)
    simpa only [Category.assoc] using k

/-- `∀q ∈ A. agree(q, p)`, in the variables `(p, A)`, for an arbitrary code `A`. -/
private abbrev agreeAllCodes (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :=
  pull (lift (snd _ _) (fst _ _)) (forallMem ρ (agree ρ 𝒩))

variable (ρ) in
/-- Functionality as a subobject of all codes: the graphs of the Ω-partial maps `N ⇀ N`. -/
def functionalLocus : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :=
  pull (lift (𝟙 _) (𝟙 _)) (forallMem ρ (agreeAllCodes ρ 𝒩))

theorem factors_functionalLocus (A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    (functionalLocus ρ 𝒩).Factors A ↔ IsFunctional ρ 𝒩 A := by
  rw [functionalLocus, holds_pull, comp_lift, Category.comp_id, holds_forallMem]
  simp only [holds_pull, comp_lift, lift_snd, lift_fst, holds_forallMem, factors_agree,
    Category.assoc]
  constructor
  · intro h S e p q hp hq hpq
    have k := h e p hp (𝟙 S) q (by rwa [Category.id_comp]) (𝟙 S)
      (by simpa only [Category.id_comp] using hpq)
    simpa only [Category.id_comp] using k
  · intro h S e p hp S' e' q hq S'' e'' hpq
    have k := h (e'' ≫ e' ≫ e) (e'' ≫ e' ≫ p) (e'' ≫ q)
      (by simpa only [Category.assoc] using (hp.reindex (e'' ≫ e')))
      (by simpa only [Category.assoc] using hq.reindex e'')
      (by simpa only [Category.assoc] using hpq)
    simpa only [Category.assoc] using k

theorem isDecidable_functional : Truth.IsDecidable ρ (functional ρ 𝒩) := by
  have hagree : Truth.IsDecidable ρ (agree ρ 𝒩) :=
    ((isDecidable_eqN 𝒩).pull _).implies ((isDecidable_eqN 𝒩).pull _)
  rw [Truth.IsDecidable, functional, Truth.name_pull]
  refine forallMem_decidable 𝒩 (fun T p a => ?_) (Subobject.factors_self _) (𝟙 _)
  rw [agreeAll, Truth.name_pull, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst]
  refine forallMem_decidable 𝒩 (fun T' q p' => ?_) (Subobject.factors_comp_arrow _) p
  have h := hagree.pull (lift q p')
  rwa [Truth.IsDecidable, Truth.name_pull] at h

theorem admissible_functional (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (functional ρ 𝒩) :=
  (isDecidable_functional 𝒩).admissible hD hbot

/-! ## The object `G` -/

variable (ρ) in
/-- **The object `G` of finite partial graphs**, ordered by inclusion. -/
abbrev obj : OmegaCat ρ :=
  (FinitePower.obj ρ (𝒩.N ⊗ 𝒩.N) 𝒩).induced (functional ρ 𝒩).arrow

variable (ρ) in
/-- The code of a finite partial graph. -/
abbrev code : (obj ρ 𝒩).carrier ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
  (functional ρ 𝒩).arrow ≫ (finite ρ _ 𝒩).arrow

theorem code_finite (g : T ⟶ (obj ρ 𝒩).carrier) :
    (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors (g ≫ code ρ 𝒩) := by
  rw [← Category.assoc]
  exact Subobject.factors_comp_arrow _

theorem code_functional (g : T ⟶ (obj ρ 𝒩).carrier) : IsFunctional ρ 𝒩 (g ≫ code ρ 𝒩) := by
  have h := (factors_functional 𝒩 (g ≫ (functional ρ 𝒩).arrow)).mp
    (Subobject.factors_comp_arrow g)
  rwa [Category.assoc] at h

instance : Mono (code ρ 𝒩) := by unfold code; infer_instance

/-- Graphs are determined by their members. -/
theorem ext {g g' : T ⟶ (obj ρ 𝒩).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ code ρ 𝒩) ↔ Mem ρ p (e ≫ g' ≫ code ρ 𝒩)) : g = g' :=
  (cancel_mono (code ρ 𝒩)).mp (FinitePower.ext h)

/-- The order of `G` is inclusion of graphs. -/
theorem relates_iff (g g' : T ⟶ (obj ρ 𝒩).carrier) :
    (obj ρ 𝒩).relates g g' ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ code ρ 𝒩) → Mem ρ p (e ≫ g' ≫ code ρ 𝒩) := by
  rw [OmegaCat.induced_relates, obj_relates]
  simp only [Category.assoc]

theorem matrix_eq : (obj ρ 𝒩).matrix = pull (lift (fst _ _ ≫ (functional ρ 𝒩).arrow)
    (snd _ _ ≫ (functional ρ 𝒩).arrow)) (FinitePower.obj ρ (𝒩.N ⊗ 𝒩.N) 𝒩).matrix :=
  Matrix.eq_of_pairs fun _ x y => by
    rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
    exact OmegaCat.induced_relates _ _ x y

/-- The inclusion order of `G` is `Σ`-classified. -/
theorem admissible_obj_matrix (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (obj ρ 𝒩).matrix := by
  rw [matrix_eq]
  exact admissible_pullback ρ σ _ (admissible_matrix 𝒩 hD hbot (decidable_eqPair 𝒩))

/-- **`G` is overt and its inclusion order is `Σ`-classified**, given an overt `N`. -/
theorem isSemidecidableBasis (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : IsSemidecidableBasis σ (obj ρ 𝒩) where
  overt := Overt.subobject hD (FinitePower.overt 𝒩 (hN.product hN) hN)
    (admissible_functional 𝒩 hD hbot)
  classified := admissible_obj_matrix 𝒩 hD hbot

/-! ## Constructing graphs -/

/-- The graph with a given finite functional code. -/
def ofCode {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hA : (finite ρ _ 𝒩).Factors A)
    (hf : IsFunctional ρ 𝒩 A) : T ⟶ (obj ρ 𝒩).carrier :=
  (functional ρ 𝒩).factorThru ((finite ρ _ 𝒩).factorThru A hA)
    ((factors_functional 𝒩 _).mpr (by rwa [Subobject.factorThru_arrow]))

@[simp] theorem ofCode_code {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : (finite ρ _ 𝒩).Factors A) (hf : IsFunctional ρ 𝒩 A) :
    ofCode 𝒩 hA hf ≫ code ρ 𝒩 = A := by
  rw [ofCode, code, ← Category.assoc, Subobject.factorThru_arrow, Subobject.factorThru_arrow]

theorem comp_ofCode (d : S ⟶ T) {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : (finite ρ _ 𝒩).Factors A) (hf : IsFunctional ρ 𝒩 A) :
    d ≫ ofCode 𝒩 hA hf = ofCode 𝒩 (A := d ≫ A) (holds_precomp hA d) (hf.reindex 𝒩 d) :=
  (cancel_mono (code ρ 𝒩)).mp (by rw [Category.assoc, ofCode_code, ofCode_code])

variable (ρ) in
/-- The empty graph. -/
def empty : 𝟙_ C ⟶ (obj ρ 𝒩).carrier :=
  ofCode 𝒩 (A := FinitePower.empty ρ _) (by
    simpa only [toUnit_unit, Category.id_comp] using empty_finite (ρ := ρ) 𝒩 (𝟙_ C))
    (fun S e p q hp _ _ => (factors_graph_id _ _).mp
      (((mem_empty p e).mp hp).factors (graph (𝟙 _)) (lift (q ≫ snd _ _) (p ≫ snd _ _))))

theorem mem_empty_iff (p : S ⟶ 𝒩.N ⊗ 𝒩.N) (e : S ⟶ 𝟙_ C) :
    Mem ρ p (e ≫ empty ρ 𝒩 ≫ code ρ 𝒩) ↔ Truth.Degenerate ρ S := by
  rw [empty, ofCode_code, mem_empty]

/-- The singleton graph `{(n, m)}`. -/
def single : 𝒩.N ⊗ 𝒩.N ⟶ (obj ρ 𝒩).carrier :=
  ofCode 𝒩 (A := lift (toUnit _ ≫ FinitePower.empty ρ _) (𝟙 _) ≫ adjoin ρ _)
    (adjoin_finite 𝒩 (empty_finite 𝒩 _) _) (by
      intro S e p q hp hq _
      have k : ∀ {r : S ⟶ 𝒩.N ⊗ 𝒩.N}, Mem ρ r (e ≫ lift (toUnit _ ≫ FinitePower.empty ρ _)
          (𝟙 _) ≫ adjoin ρ _) → r = e := by
        intro r hr
        rw [comp_adjoin, Category.comp_id] at hr
        have k := mem_adjoin_cases hr (pull (lift r e) (graph (𝟙 _)))
          (fun S' d hd => ((mem_empty (d ≫ r) (d ≫ e ≫ toUnit _)).mp (by
            simpa only [Category.assoc] using hd)).factors _ _)
          (fun S' d hd => by rw [holds_pull, comp_lift, factors_graph_id]; exact hd)
        rwa [holds_pull, Category.id_comp, factors_graph_id] at k
      rw [k hp, k hq])

theorem mem_single_iff (p : S ⟶ 𝒩.N ⊗ 𝒩.N) (q : S ⟶ 𝒩.N ⊗ 𝒩.N) :
    Mem ρ p (q ≫ single 𝒩 ≫ code ρ 𝒩) ↔ p = q := by
  rw [single, ofCode_code, comp_adjoin, Category.comp_id]
  constructor
  · intro h
    have k := mem_adjoin_cases h (pull (lift p q) (graph (𝟙 _)))
      (fun S' d hd => ((mem_empty (d ≫ p) (d ≫ q ≫ toUnit _)).mp (by
        simpa only [Category.assoc] using hd)).factors _ _)
      (fun S' d hd => by rw [holds_pull, comp_lift, factors_graph_id]; exact hd)
    rwa [holds_pull, Category.id_comp, factors_graph_id] at k
  · rintro rfl
    exact mem_adjoin_self _ _

/-- The union of two graphs below a common functional code `B`. -/
def unionBelow (g g' : T ⟶ (obj ρ 𝒩).carrier) {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hB : IsFunctional ρ 𝒩 B)
    (hg : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ code ρ 𝒩) → Mem ρ p (e ≫ B))
    (hg' : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g' ≫ code ρ 𝒩) → Mem ρ p (e ≫ B)) : T ⟶ (obj ρ 𝒩).carrier :=
  ofCode 𝒩 (union_finite 𝒩 (code_finite 𝒩 g) (code_finite 𝒩 g'))
    (hB.mono 𝒩 fun S e p hp => by
      rw [comp_union] at hp
      have k := mem_union_cases hp (pull (lift p (e ≫ B)) (Family.universal ρ _))
        (fun S' d hd => by
          rw [holds_pull, comp_lift]
          simpa only [Category.assoc] using
            hg (d ≫ e) (d ≫ p) (by simpa only [Category.assoc] using hd))
        (fun S' d hd => by
          rw [holds_pull, comp_lift]
          simpa only [Category.assoc] using
            hg' (d ≫ e) (d ≫ p) (by simpa only [Category.assoc] using hd))
      simpa only [holds_pull, Category.id_comp] using k)

theorem unionBelow_code (g g' : T ⟶ (obj ρ 𝒩).carrier) {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hB : IsFunctional ρ 𝒩 B) (hg hg') :
    unionBelow 𝒩 g g' hB hg hg' ≫ code ρ 𝒩 = lift (g ≫ code ρ 𝒩) (g' ≫ code ρ 𝒩) ≫ union ρ _ :=
  ofCode_code ..

/-- The union of two graphs below `B` lies below `B`. -/
theorem unionBelow_le (g g' : T ⟶ (obj ρ 𝒩).carrier) {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hB : IsFunctional ρ 𝒩 B) (hg hg') ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N)
    (hp : Mem ρ p (e ≫ unionBelow 𝒩 g g' hB hg hg' ≫ code ρ 𝒩)) : Mem ρ p (e ≫ B) := by
  rw [unionBelow_code, comp_union] at hp
  have k := mem_union_cases hp (pull (lift p (e ≫ B)) (Family.universal ρ _))
    (fun S' d hd => by
      rw [holds_pull, comp_lift]
      simpa only [Category.assoc] using
        hg (d ≫ e) (d ≫ p) (by simpa only [Category.assoc] using hd))
    (fun S' d hd => by
      rw [holds_pull, comp_lift]
      simpa only [Category.assoc] using
        hg' (d ≫ e) (d ≫ p) (by simpa only [Category.assoc] using hd))
  simpa only [holds_pull, Category.id_comp] using k

theorem le_unionBelow_left (g g' : T ⟶ (obj ρ 𝒩).carrier)
    {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hB : IsFunctional ρ 𝒩 B) (hg hg') :
    (obj ρ 𝒩).relates g (unionBelow 𝒩 g g' hB hg hg') :=
  (relates_iff 𝒩 _ _).mpr fun S e p hp => by
    rw [unionBelow_code, comp_union]
    exact mem_union_left _ hp

theorem le_unionBelow_right (g g' : T ⟶ (obj ρ 𝒩).carrier)
    {B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (hB : IsFunctional ρ 𝒩 B) (hg hg') :
    (obj ρ 𝒩).relates g' (unionBelow 𝒩 g g' hB hg hg') :=
  (relates_iff 𝒩 _ _).mpr fun S e p hp => by
    rw [unionBelow_code, comp_union]
    exact mem_union_right _ hp

/-- The empty graph is least. -/
theorem empty_le (g : T ⟶ (obj ρ 𝒩).carrier) :
    (obj ρ 𝒩).relates (toUnit T ≫ empty ρ 𝒩) g :=
  (relates_iff 𝒩 _ _).mpr fun S e p hp => by
    have hp' : Mem ρ p ((e ≫ toUnit T) ≫ empty ρ 𝒩 ≫ code ρ 𝒩) := by
      simpa only [Category.assoc] using hp
    exact ((mem_empty_iff 𝒩 p _).mp hp').factors _ _

/-- `{p} ⊆ g` exactly when `p ∈ g`. -/
theorem single_le_iff (q : T ⟶ 𝒩.N ⊗ 𝒩.N) (g : T ⟶ (obj ρ 𝒩).carrier) :
    (obj ρ 𝒩).relates (q ≫ single 𝒩) g ↔ Mem ρ q (g ≫ code ρ 𝒩) := by
  rw [relates_iff]
  constructor
  · intro h
    have k := h (𝟙 T) q (by
      rw [Category.id_comp, Category.assoc, mem_single_iff])
    simpa only [Category.id_comp] using k
  · intro h S e p hp
    have hp' : Mem ρ p ((e ≫ q) ≫ single 𝒩 ≫ code ρ 𝒩) := by
      simpa only [Category.assoc] using hp
    rw [mem_single_iff] at hp'
    rw [hp']
    simpa only [Category.assoc] using h.reindex e

end FiniteGraph

end EffectiveDomainTheory
