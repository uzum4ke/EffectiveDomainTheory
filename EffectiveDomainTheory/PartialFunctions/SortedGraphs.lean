import EffectiveDomainTheory.PartialFunctions.FiniteEnumerations
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseDiagrams
import EffectiveDomainTheory.Foundations.ListObjects

/-!
# Finite graphs as sorted lists (Definition 30.1)

"Let `FG` be the object of finite partial graphs from `N` to `N`. A graph is represented
canonically by a finite list of pairs, sorted by first coordinate, with no repeated first
coordinate."

`FiniteGraph.obj` describes the graphs as the finite functional subsets of `N × N`. This file gives
the representation by lists, with the internal list object `ListObject.obj` of `N × N`.

* `SortedGraph.entries` is the finite set of the entries of a list and `SortedGraph.sorted` is the
  object of the lists whose first coordinates increase strictly, both by recursion on lists
  (`SortedGraph.nil_entries`, `SortedGraph.cons_entries`, `SortedGraph.sorted_cons`).
* The entries of a sorted list form a functional relation (`SortedGraph.functional_of_sorted`). A
  sorted list is determined by its entries (`SortedGraph.eq_of_entries_eq`), and every finite graph
  is the set of entries of a sorted list (`SortedGraph.exists_sorted`), by insertion
  (`SortedGraph.exists_insert`).
* Hence **the object of sorted lists, ordered by inclusion of entries, is isomorphic to the object
  of finite graphs** (`SortedGraph.iso`).
* **Normalization** (`SortedGraph.normalize`) is a regular epimorphism from all lists to the sorted
  ones. A valid list, that is one with functional entries, is sent to the sorted list with the same
  entries, a sorted list to itself, and an invalid list to the empty list.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X Γ Δ : C}

/-! ## Preliminaries -/

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-- The strict order of the numerals is transitive. -/
theorem lt_trans {i j k : T ⟶ 𝒩.N} (h : 𝒩.lt.Factors (lift i j)) (h' : 𝒩.lt.Factors (lift j k)) :
    𝒩.lt.Factors (lift i k) := by
  obtain ⟨S, e, he, d, hd⟩ := (𝒩.factors_lt i j).mp h
  refine holds_of_cover e ?_
  rw [comp_lift]
  have k' := holds_precomp h' e
  rw [comp_lift, factors_lt] at k'
  refine (factors_lt ..).mpr (k'.map fun V c ⟨d', hd'⟩ =>
    ⟨lift d' (c ≫ d ≫ 𝒩.succ) ≫ 𝒩.add, ?_⟩)
  have key : lift (c ≫ d ≫ 𝒩.succ) (c ≫ (e ≫ i) ≫ 𝒩.succ) ≫ 𝒩.add = c ≫ (e ≫ j) ≫ 𝒩.succ := by
    rw [← hd, ← Category.assoc c d, succ_add]
    simp only [Category.assoc, comp_lift_assoc]
  rw [add_assoc, key, hd']

end NumeralObject

namespace FinitePower

/-- Elimination of `y ∈ A ∪ {x}` into a predicate at an element of the context. -/
theorem mem_adjoin_holds {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} {x : T ⟶ X}
    (h : Mem ρ y (lift A x ≫ adjoin ρ X)) {R : Subobject Δ} (w : T ⟶ Δ)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → R.Factors (e ≫ w))
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ y = e ≫ x → R.Factors (e ≫ w)) : R.Factors w := by
  have k := mem_adjoin_cases h (pull w R) (fun S e he => (holds_pull ..).mpr (h1 e he))
    (fun S e he => (holds_pull ..).mpr (h2 e he))
  rwa [holds_pull, Category.id_comp] at k

/-- Elimination of `y ∈ A ∪ {x}` into membership. -/
theorem mem_adjoin_elim {y : T ⟶ X} {A : T ⟶ Power (Ω := Ω) X} {x : T ⟶ X}
    (h : Mem ρ y (lift A x ≫ adjoin ρ X)) (B : T ⟶ Power (Ω := Ω) X)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Mem ρ (e ≫ y) (e ≫ A) → Mem ρ (e ≫ y) (e ≫ B))
    (h2 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ y = e ≫ x → Mem ρ (e ≫ y) (e ≫ B)) : Mem ρ y B :=
  mem_adjoin_holds h (R := Family.universal ρ X) (lift y B)
    (fun S e he => by rw [comp_lift]; exact h1 e he)
    (fun S e he => by rw [comp_lift]; exact h2 e he)

/-- `A ∪ {x} = A` for `x ∈ A`. -/
theorem adjoin_of_mem {A : T ⟶ Power (Ω := Ω) X} {x : T ⟶ X} (h : Mem ρ x A) :
    lift A x ≫ adjoin ρ X = A := by
  refine ext (ρ := ρ) fun S e y => ?_
  rw [comp_adjoin]
  refine ⟨fun hy => mem_adjoin_elim hy _ (fun V c hc => hc) (fun V c hc => ?_),
    fun hy => mem_adjoin_of_mem _ hy⟩
  rw [hc]
  exact (h.reindex e).reindex c

private theorem mem_adjoin_swap {A : T ⟶ Power (Ω := Ω) X} {x y z : T ⟶ X}
    (h : Mem ρ z (lift (lift A x ≫ adjoin ρ X) y ≫ adjoin ρ X)) :
    Mem ρ z (lift (lift A y ≫ adjoin ρ X) x ≫ adjoin ρ X) := by
  refine mem_adjoin_elim h _ (fun S e he => ?_) (fun S e he => ?_)
  · rw [comp_adjoin] at he
    simp only [comp_adjoin]
    refine mem_adjoin_elim he _ (fun V c hc => ?_) (fun V c hc => ?_)
    · simp only [comp_adjoin]
      exact mem_adjoin_of_mem _ (mem_adjoin_of_mem _ hc)
    · simp only [comp_adjoin]
      rw [hc]
      exact mem_adjoin_self _ _
  · simp only [comp_adjoin]
    rw [he]
    exact mem_adjoin_of_mem _ (mem_adjoin_self _ _)

/-- `(A ∪ {x}) ∪ {y} = (A ∪ {y}) ∪ {x}`. -/
theorem adjoin_comm (A : T ⟶ Power (Ω := Ω) X) (x y : T ⟶ X) :
    lift (lift A x ≫ adjoin ρ X) y ≫ adjoin ρ X =
      lift (lift A y ≫ adjoin ρ X) x ≫ adjoin ρ X := by
  refine ext (ρ := ρ) fun S e z => ?_
  simp only [comp_adjoin]
  exact ⟨mem_adjoin_swap, mem_adjoin_swap⟩

end FinitePower

namespace SortedGraph

open FinitePower

variable (𝒩 : NumeralObject C)

/-! ## Entries above a given one -/

variable (ρ) in
/-- Every member of `A` has a first coordinate larger than that of `a`, in every context. -/
def Below (a : T ⟶ 𝒩.N ⊗ 𝒩.N) (A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ 𝒩.N ⊗ 𝒩.N), Mem ρ x (e ≫ A) →
    𝒩.lt.Factors (lift ((e ≫ a) ≫ fst _ _) (x ≫ fst _ _))

/-- `a₁ < x₁`, in the variables `(x, a)`. -/
def above : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (𝒩.N ⊗ 𝒩.N)) :=
  pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _)) 𝒩.lt

theorem factors_above (x a : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    (above 𝒩).Factors (lift x a) ↔ 𝒩.lt.Factors (lift (a ≫ fst _ _) (x ≫ fst _ _)) := by
  rw [above, holds_pull, comp_lift, lift_snd_assoc, lift_fst_assoc]

theorem holds_below (a : T ⟶ 𝒩.N ⊗ 𝒩.N) (A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) :
    (forallMem ρ (above 𝒩)).Factors (lift A a) ↔ Below ρ 𝒩 a A := by
  rw [holds_forallMem]
  simp only [factors_above]
  rfl

variable {𝒩}

namespace Below

variable {a b : T ⟶ 𝒩.N ⊗ 𝒩.N} {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}

theorem reindex (h : Below ρ 𝒩 a A) (e : S ⟶ T) : Below ρ 𝒩 (e ≫ a) (e ≫ A) := fun V d x hx => by
  have k := h (d ≫ e) x (by rwa [Category.assoc])
  rwa [Category.assoc d e a] at k

theorem lt_of_mem (h : Below ρ 𝒩 a A) {x : T ⟶ 𝒩.N ⊗ 𝒩.N} (hx : Mem ρ x A) :
    𝒩.lt.Factors (lift (a ≫ fst _ _) (x ≫ fst _ _)) := by
  have k := h (𝟙 T) x (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

/-- A member with the first coordinate of `a` is a contradiction. -/
theorem degenerate (h : Below ρ 𝒩 a A) {x : T ⟶ 𝒩.N ⊗ 𝒩.N} (hx : Mem ρ x A)
    (hxa : x ≫ fst _ _ = a ≫ fst _ _) : Truth.Degenerate ρ T :=
  𝒩.degenerate_of_lt_self ρ (k := a ≫ fst _ _) (by
    have k := h.lt_of_mem hx
    rwa [hxa] at k)

theorem empty (a : T ⟶ 𝒩.N ⊗ 𝒩.N) : Below ρ 𝒩 a (toUnit T ≫ FinitePower.empty ρ _) :=
  fun S e x hx => by
    rw [← Category.assoc, mem_empty] at hx
    exact hx.factors _ _

theorem adjoin (h : Below ρ 𝒩 a A) (hb : 𝒩.lt.Factors (lift (a ≫ fst _ _) (b ≫ fst _ _))) :
    Below ρ 𝒩 a (lift A b ≫ FinitePower.adjoin ρ _) := fun S e x hx => by
  rw [comp_adjoin] at hx
  refine mem_adjoin_holds hx _ (fun V c hc => ?_) (fun V c hc => ?_)
  · have k := (h.reindex e).reindex c |>.lt_of_mem hc
    rw [comp_lift]
    simpa only [Category.assoc] using k
  · have k := holds_precomp hb (c ≫ e)
    rw [comp_lift] at k ⊢
    rw [← Category.assoc c x, hc]
    simpa only [Category.assoc] using k

theorem trans (h : Below ρ 𝒩 b A) (hab : 𝒩.lt.Factors (lift (a ≫ fst _ _) (b ≫ fst _ _))) :
    Below ρ 𝒩 a A := fun S e x hx => by
  have k := holds_precomp hab e
  rw [comp_lift] at k
  refine NumeralObject.lt_trans (j := (e ≫ b) ≫ fst _ _) ?_ (h e x hx)
  simpa only [Category.assoc] using k

end Below

/-- `A ∪ {a}` is functional when `A` is and `a` is below `A`. -/
theorem functional_adjoin {a : T ⟶ 𝒩.N ⊗ 𝒩.N} {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : FiniteGraph.IsFunctional ρ 𝒩 A) (ha : Below ρ 𝒩 a A) :
    FiniteGraph.IsFunctional ρ 𝒩 (lift A a ≫ adjoin ρ _) := by
  intro S e p q hp hq hpq
  rw [comp_adjoin] at hp hq
  refine (factors_graph_id _ _).mp ?_
  refine mem_adjoin_holds hp _ (fun V c hc => ?_) (fun V c hc => ?_)
  · have hq' := hq.reindex c
    rw [comp_adjoin] at hq'
    refine mem_adjoin_holds hq' _ (fun W d hd => ?_) (fun W d hd => ?_)
    · have k := hA (d ≫ c ≫ e) (d ≫ c ≫ p) (d ≫ c ≫ q)
        (by simpa only [Category.assoc] using hc.reindex d)
        (by simpa only [Category.assoc] using hd)
        (by simpa only [Category.assoc] using congrArg (fun t => d ≫ c ≫ t) hpq)
      rw [comp_lift, comp_lift, factors_graph_id]
      simpa only [Category.assoc] using k
    · refine Truth.Degenerate.factors (((ha.reindex e).reindex c).reindex d |>.degenerate
        (hc.reindex d) ?_) _ _
      have k := congrArg (fun t => d ≫ c ≫ t) hpq
      simp only [Category.assoc] at k ⊢
      rw [← k]
      simpa only [Category.assoc] using congrArg (fun t => t ≫ fst _ _) hd
  · have hq' := hq.reindex c
    rw [comp_adjoin] at hq'
    refine mem_adjoin_holds hq' _ (fun W d hd => ?_) (fun W d hd => ?_)
    · refine Truth.Degenerate.factors (((ha.reindex e).reindex c).reindex d |>.degenerate hd ?_) _ _
      have k := congrArg (fun t => d ≫ c ≫ t) hpq
      simp only [Category.assoc] at k ⊢
      rw [k]
      simpa only [Category.assoc] using congrArg (fun t => d ≫ t ≫ fst _ _) hc
    · rw [comp_lift, comp_lift, factors_graph_id]
      have k₁ := congrArg (fun t => d ≫ t ≫ snd _ _) hc
      have k₂ := congrArg (fun t => t ≫ snd _ _) hd
      simp only [Category.assoc] at k₁ k₂ ⊢
      rw [k₁, k₂]

private theorem mem_of_adjoin_eq {a : T ⟶ 𝒩.N ⊗ 𝒩.N} {A B : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : Below ρ 𝒩 a A) (h : lift A a ≫ adjoin ρ _ = lift B a ≫ adjoin ρ _)
    {x : T ⟶ 𝒩.N ⊗ 𝒩.N} (hx : Mem ρ x A) : Mem ρ x B := by
  have k : Mem ρ x (lift B a ≫ adjoin ρ _) := h ▸ mem_adjoin_of_mem a hx
  refine mem_adjoin_elim k _ (fun S e he => he) (fun S e he => ?_)
  exact ((hA.reindex e).degenerate (hx.reindex e) (by rw [he])).factors _ _

/-- The least entry and the other entries are determined by the set of all entries. -/
theorem below_unique {a a' : T ⟶ 𝒩.N ⊗ 𝒩.N} {A A' : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : Below ρ 𝒩 a A) (hA' : Below ρ 𝒩 a' A')
    (h : lift A a ≫ adjoin ρ _ = lift A' a' ≫ adjoin ρ _) : a = a' ∧ A = A' := by
  have ha : a = a' := by
    refine (factors_graph_id a a').mp ?_
    have k : Mem ρ a (lift A' a' ≫ adjoin ρ _) := h ▸ mem_adjoin_self A a
    have k' : Mem ρ a' (lift A a ≫ adjoin ρ _) := h ▸ mem_adjoin_self A' a'
    refine mem_adjoin_holds k _ (fun S c hc => ?_) (fun S c hc => ?_)
    · have l₁ := (hA'.reindex c).lt_of_mem hc
      have k₁ := k'.reindex c
      rw [comp_adjoin] at k₁
      refine mem_adjoin_holds k₁ _ (fun V d hd => ?_) (fun V d hd => ?_)
      · have l₂ := ((hA.reindex c).reindex d).lt_of_mem hd
        have l₃ := holds_precomp l₁ d
        rw [comp_lift, ← Category.assoc d (c ≫ a'), ← Category.assoc d (c ≫ a)] at l₃
        exact (𝒩.degenerate_of_lt_self ρ (NumeralObject.lt_trans l₂ l₃)).factors _ _
      · have l₃ := holds_precomp l₁ d
        rw [comp_lift, ← Category.assoc d (c ≫ a'), ← Category.assoc d (c ≫ a), hd] at l₃
        exact (𝒩.degenerate_of_lt_self ρ l₃).factors _ _
    · rw [comp_lift]
      exact (factors_graph_id _ _).mpr hc
  subst ha
  refine ⟨rfl, FinitePower.ext (ρ := ρ) fun S e x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact mem_of_adjoin_eq (hA.reindex e) (by rw [← comp_adjoin, ← comp_adjoin, h]) hx
  · exact mem_of_adjoin_eq (hA'.reindex e) (by rw [← comp_adjoin, ← comp_adjoin, h]) hx

/-! ## Sorted lists -/

variable [HasFiniteCoproducts C]

variable (ρ 𝒩) in
/-- Finite lists of pairs of numerals. -/
abbrev Lists : C := ListObject.obj ρ 𝒩 (𝒩.N ⊗ 𝒩.N)

variable (ρ 𝒩) in
/-- `(a, (A, s)) ↦ (A ∪ {a}, s ∧ ∀x ∈ A. a₁ < x₁)`. -/
def step : (𝒩.N ⊗ 𝒩.N) ⊗ (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Ω) ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Ω :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ adjoin ρ _)
    (Truth.name ρ (pull (snd _ _ ≫ snd _ _) (Truth.value ρ) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) (forallMem ρ (above 𝒩))))

variable (ρ 𝒩) in
/-- The entries of a list, and the truth value of its being sorted. -/
def scan : Lists ρ 𝒩 ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ Ω :=
  ListObject.rec (lift (FinitePower.empty ρ _) (Truth.top ρ)) (step ρ 𝒩)

variable (ρ 𝒩) in
/-- The set of the entries of a list. -/
def entries : Lists ρ 𝒩 ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) := scan ρ 𝒩 ≫ fst _ _

variable (ρ 𝒩) in
/-- **The sorted lists**: the first coordinates increase strictly. -/
def sorted : Subobject (Lists ρ 𝒩) := pull (scan ρ 𝒩 ≫ snd _ _) (Truth.value ρ)

private theorem scan_nil (T : C) : (toUnit T ≫ ListObject.nil ρ 𝒩 (𝒩.N ⊗ 𝒩.N)) ≫ scan ρ 𝒩 =
    lift (toUnit T ≫ FinitePower.empty ρ _) (toUnit T ≫ Truth.top ρ) := by
  rw [scan, Category.assoc, ListObject.rec_nil, comp_lift]

private theorem scan_cons (a : T ⟶ 𝒩.N ⊗ 𝒩.N) (l : T ⟶ Lists ρ 𝒩) :
    (lift a l ≫ ListObject.cons) ≫ scan ρ 𝒩 = lift a (l ≫ scan ρ 𝒩) ≫ step ρ 𝒩 := by
  rw [scan, ListObject.rec_cons]

theorem nil_entries (T : C) : (toUnit T ≫ ListObject.nil ρ 𝒩 (𝒩.N ⊗ 𝒩.N)) ≫ entries ρ 𝒩 =
    toUnit T ≫ FinitePower.empty ρ _ := by
  rw [entries, ← Category.assoc, scan_nil, lift_fst]

theorem cons_entries (a : T ⟶ 𝒩.N ⊗ 𝒩.N) (l : T ⟶ Lists ρ 𝒩) :
    (lift a l ≫ ListObject.cons) ≫ entries ρ 𝒩 = lift (l ≫ entries ρ 𝒩) a ≫ adjoin ρ _ := by
  rw [entries, ← Category.assoc, scan_cons, step, Category.assoc, lift_fst, ← Category.assoc,
    comp_lift, lift_snd_assoc, lift_fst, Category.assoc]

theorem sorted_nil (T : C) :
    (sorted ρ 𝒩).Factors (toUnit T ≫ ListObject.nil ρ 𝒩 (𝒩.N ⊗ 𝒩.N)) := by
  rw [sorted, holds_pull, ← Category.assoc, scan_nil, lift_snd]
  exact (Truth.holds_name ρ ⊤ _).mpr (holds_top _)

/-- `a :: l` is sorted when `l` is sorted and `a` is below its entries. -/
theorem sorted_cons (a : T ⟶ 𝒩.N ⊗ 𝒩.N) (l : T ⟶ Lists ρ 𝒩) :
    (sorted ρ 𝒩).Factors (lift a l ≫ ListObject.cons) ↔
      (sorted ρ 𝒩).Factors l ∧ Below ρ 𝒩 a (l ≫ entries ρ 𝒩) := by
  rw [← holds_below, entries, sorted, holds_pull, holds_pull, ← Category.assoc, scan_cons, step,
    Category.assoc, lift_snd]
  refine (Truth.holds_name ρ _ _).trans ?_
  rw [holds_inf, holds_pull, holds_pull, comp_lift, lift_snd_assoc, lift_snd_assoc, lift_fst,
    Category.assoc, Category.assoc]

/-! ## Sorted lists and finite graphs -/

/-- The entries of a list form a finite set. -/
theorem entries_finite (l : T ⟶ Lists ρ 𝒩) :
    (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors (l ≫ entries ρ 𝒩) := by
  let P : Subobject (Lists ρ 𝒩 ⊗ 𝟙_ C) :=
    pull (fst _ _ ≫ entries ρ 𝒩) (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩)
  have hP : ∀ {S : C} (l : S ⟶ Lists ρ 𝒩) (γ : S ⟶ 𝟙_ C), P.Factors (lift l γ) ↔
      (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors (l ≫ entries ρ 𝒩) := by
    intro S l γ
    rw [holds_pull, lift_fst_assoc]
  refine (hP l (toUnit T)).mp (ListObject.induction P (fun S γ => ?_) (fun S a l ih γ => ?_) l _)
  · rw [hP, nil_entries]
    exact empty_finite 𝒩 S
  · rw [hP, cons_entries]
    have k := ih (𝟙 S) γ
    rw [hP, Category.id_comp] at k
    exact adjoin_finite 𝒩 k a

/-- The entries of a sorted list form a functional relation. -/
theorem functional_of_sorted {l : T ⟶ Lists ρ 𝒩} (hl : (sorted ρ 𝒩).Factors l) :
    FiniteGraph.IsFunctional ρ 𝒩 (l ≫ entries ρ 𝒩) := by
  let P : Subobject (Lists ρ 𝒩 ⊗ 𝟙_ C) := pull (fst _ _) (implies ρ (sorted ρ 𝒩)
    (pull (entries ρ 𝒩) (FiniteGraph.functionalLocus ρ 𝒩)))
  have hP : ∀ {S : C} (l : S ⟶ Lists ρ 𝒩) (γ : S ⟶ 𝟙_ C), P.Factors (lift l γ) ↔
      ∀ ⦃V : C⦄ (e : V ⟶ S), (sorted ρ 𝒩).Factors (e ≫ l) →
        FiniteGraph.IsFunctional ρ 𝒩 ((e ≫ l) ≫ entries ρ 𝒩) := by
    intro S l γ
    rw [holds_pull, lift_fst, holds_implies]
    simp only [holds_pull, FiniteGraph.factors_functionalLocus]
  have key := (hP l (toUnit T)).mp (ListObject.induction P (fun S γ => ?_)
    (fun S a l ih γ => ?_) l _) (𝟙 T) (by rwa [Category.id_comp])
  · rwa [Category.id_comp] at key
  · refine (hP _ γ).mpr fun V e _ => ?_
    rw [← Category.assoc, comp_toUnit, nil_entries]
    intro W d p q hp _ _
    rw [← Category.assoc, mem_empty] at hp
    exact (factors_graph_id _ _).mp (hp.factors (graph (𝟙 _)) _)
  · refine (hP _ γ).mpr fun V e he => ?_
    rw [← Category.assoc, comp_lift, sorted_cons] at he
    rw [← Category.assoc, comp_lift, cons_entries]
    have k := (hP _ _).mp (ih e (toUnit V)) (𝟙 V) (by rw [Category.id_comp]; exact he.1)
    rw [Category.id_comp] at k
    exact functional_adjoin k he.2

/-- **A sorted list is determined by its entries.** -/
theorem eq_of_entries_eq {l l' : T ⟶ Lists ρ 𝒩} (hl : (sorted ρ 𝒩).Factors l)
    (hl' : (sorted ρ 𝒩).Factors l') (h : l ≫ entries ρ 𝒩 = l' ≫ entries ρ 𝒩) : l = l' := by
  let H : Subobject (Lists ρ 𝒩 ⊗ Lists ρ 𝒩) := pull (fst _ _) (sorted ρ 𝒩) ⊓
    pull (snd _ _) (sorted ρ 𝒩) ⊓
    pull (lift (fst _ _ ≫ entries ρ 𝒩) (snd _ _ ≫ entries ρ 𝒩)) (graph (𝟙 _))
  let P : Subobject (Lists ρ 𝒩 ⊗ Lists ρ 𝒩) := implies ρ H (graph (𝟙 _))
  have hP : ∀ {S : C} (l l' : S ⟶ Lists ρ 𝒩), P.Factors (lift l l') ↔
      ∀ ⦃V : C⦄ (e : V ⟶ S), (sorted ρ 𝒩).Factors (e ≫ l) → (sorted ρ 𝒩).Factors (e ≫ l') →
        (e ≫ l) ≫ entries ρ 𝒩 = (e ≫ l') ≫ entries ρ 𝒩 → e ≫ l = e ≫ l' := by
    intro S l l'
    simp only [P, H, holds_implies, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_fst_assoc, lift_snd_assoc, factors_graph_id, and_imp]
  have key := (hP l l').mp (ListObject.induction P (fun S γ => ?_)
    (fun S a l ih γ => ?_) l l') (𝟙 T) (by rwa [Category.id_comp]) (by rwa [Category.id_comp])
    (by rwa [Category.id_comp, Category.id_comp])
  · rwa [Category.id_comp, Category.id_comp] at key
  · -- the empty list
    refine (hP _ γ).mpr fun V e _ _ hE => ?_
    rw [← Category.assoc, comp_toUnit] at hE ⊢
    refine (factors_graph_id _ _).mp ?_
    let Q : Subobject (Lists ρ 𝒩 ⊗ 𝟙_ C) := implies ρ
      (pull (lift (toUnit _ ≫ FinitePower.empty ρ _) (fst _ _ ≫ entries ρ 𝒩)) (graph (𝟙 _)))
      (pull (lift (toUnit _ ≫ ListObject.nil ρ 𝒩 _) (fst _ _)) (graph (𝟙 _)))
    have hQ : ∀ {W : C} (m : W ⟶ Lists ρ 𝒩) (γ : W ⟶ 𝟙_ C), Q.Factors (lift m γ) ↔
        ∀ ⦃U : C⦄ (d : U ⟶ W), toUnit U ≫ FinitePower.empty ρ _ = (d ≫ m) ≫ entries ρ 𝒩 →
          toUnit U ≫ ListObject.nil ρ 𝒩 _ = d ≫ m := by
      intro W m γ
      simp only [Q, holds_implies, holds_pull, comp_lift, lift_fst, lift_fst_assoc,
        factors_graph_id, comp_toUnit_assoc, Category.assoc]
    have k := (hQ (e ≫ γ) (toUnit V)).mp (ListObject.cases Q
      (fun W δ => (hQ _ δ).mpr fun U d _ => by rw [← Category.assoc, comp_toUnit])
      (fun W b m δ => (hQ _ δ).mpr fun U d hd => by
        rw [← Category.assoc, comp_lift, cons_entries] at hd
        have hb := mem_adjoin_self (ρ := ρ) ((d ≫ m) ≫ entries ρ 𝒩) (d ≫ b)
        rw [← hd, mem_empty] at hb
        exact (factors_graph_id _ _).mp (hb.factors _ _)) (e ≫ γ) (toUnit V)) (𝟙 V)
      (by rw [Category.id_comp, ← hE, nil_entries])
    rw [Category.id_comp] at k
    exact (factors_graph_id _ _).mpr k
  · -- `a :: l`
    refine (hP _ γ).mpr fun V e h₁ h₂ hE => ?_
    rw [← Category.assoc, comp_lift] at h₁ hE ⊢
    rw [sorted_cons] at h₁
    let Q : Subobject (Lists ρ 𝒩 ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ Lists ρ 𝒩)) := implies ρ
      (pull (fst _ _) (sorted ρ 𝒩) ⊓
        pull (lift ((snd _ _ ≫ ListObject.cons) ≫ entries ρ 𝒩) (fst _ _ ≫ entries ρ 𝒩))
          (graph (𝟙 _)))
      (pull (lift (snd _ _ ≫ ListObject.cons) (fst _ _)) (graph (𝟙 _)))
    have hQ : ∀ {W : C} (m : W ⟶ Lists ρ 𝒩) (c : W ⟶ (𝒩.N ⊗ 𝒩.N) ⊗ Lists ρ 𝒩),
        Q.Factors (lift m c) ↔ ∀ ⦃U : C⦄ (d : U ⟶ W), (sorted ρ 𝒩).Factors (d ≫ m) →
          ((d ≫ c) ≫ ListObject.cons) ≫ entries ρ 𝒩 = (d ≫ m) ≫ entries ρ 𝒩 →
          (d ≫ c) ≫ ListObject.cons = d ≫ m := by
      intro W m c
      simp only [Q, holds_implies, holds_inf, holds_pull, comp_lift, lift_fst, lift_fst_assoc,
        lift_snd_assoc, factors_graph_id, and_imp, Category.assoc]
    -- the statement for the given tail
    let R : Subobject (Lists ρ 𝒩 ⊗ V) := pull (lift (fst _ _) (snd _ _ ≫ lift (e ≫ a) (e ≫ l))) Q
    have hR : ∀ {W : C} (m : W ⟶ Lists ρ 𝒩) (t : W ⟶ V), R.Factors (lift m t) ↔
        Q.Factors (lift m (lift (t ≫ e ≫ a) (t ≫ e ≫ l))) := by
      intro W m t
      rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc, comp_lift]
    have k := (hR (e ≫ γ) (𝟙 V)).mp (ListObject.cases R (fun W t => (hR _ t).mpr ?_)
      (fun W b m t => (hR _ t).mpr ?_) (e ≫ γ) (𝟙 V))
    · have k' := (hQ _ _).mp k (𝟙 V) (by rwa [Category.id_comp])
        (by simpa only [Category.id_comp] using hE)
      simpa only [Category.id_comp] using k'
    · refine (hQ _ _).mpr fun U d _ hd => ?_
      rw [comp_lift, cons_entries, ← Category.assoc d (toUnit _), comp_toUnit, nil_entries] at hd
      have hb := mem_adjoin_self (ρ := ρ) ((d ≫ t ≫ e ≫ l) ≫ entries ρ 𝒩) (d ≫ t ≫ e ≫ a)
      rw [hd, mem_empty] at hb
      exact (factors_graph_id _ _).mp (hb.factors _ _)
    · refine (hQ _ _).mpr fun U d hs hd => ?_
      rw [← Category.assoc d (lift _ _), comp_lift, sorted_cons] at hs
      rw [comp_lift, cons_entries, ← Category.assoc d (lift _ _) ListObject.cons, comp_lift,
        cons_entries] at hd
      have hb : Below ρ 𝒩 (d ≫ t ≫ e ≫ a) ((d ≫ t ≫ e ≫ l) ≫ entries ρ 𝒩) := by
        simpa only [Category.assoc] using h₁.2.reindex (d ≫ t)
      obtain ⟨h₃, h₄⟩ := below_unique hb hs.2 hd
      have h₅ : d ≫ t ≫ e ≫ l = d ≫ m := by
        have k := (hP _ _).mp (ih (d ≫ t ≫ e) (d ≫ m)) (𝟙 U)
          (by simpa only [Category.id_comp, Category.assoc] using holds_precomp h₁.1 (d ≫ t))
          (by rw [Category.id_comp]; exact hs.1)
          (by simpa only [Category.id_comp, Category.assoc] using h₄)
        simpa only [Category.id_comp, Category.assoc] using k
      rw [comp_lift, h₃, h₅, ← Category.assoc d (lift _ _), comp_lift]

/-- **Insertion.** If `l` is sorted and its entries form a functional relation with `x`, there is
a sorted list with the entries of `l` and `x`. -/
theorem exists_insert {l : T ⟶ Lists ρ 𝒩} {x : T ⟶ 𝒩.N ⊗ 𝒩.N} (hl : (sorted ρ 𝒩).Factors l)
    (hx : FiniteGraph.IsFunctional ρ 𝒩 (lift (l ≫ entries ρ 𝒩) x ≫ adjoin ρ _)) :
    Locally T (fun S e => ∃ m : S ⟶ Lists ρ 𝒩, (sorted ρ 𝒩).Factors m ∧
      m ≫ entries ρ 𝒩 = e ≫ lift (l ≫ entries ρ 𝒩) x ≫ adjoin ρ _) := by
  -- `∃m. m sorted ∧ entries(m) = A`, as a predicate of `A`
  let E : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) := existsOn (Lists ρ 𝒩)
    (pull (fst _ _) (sorted ρ 𝒩) ⊓ pull (lift (fst _ _ ≫ entries ρ 𝒩) (snd _ _)) (graph (𝟙 _)))
  have hE : ∀ {S : C} (A : S ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)), E.Factors A ↔
      Locally S (fun V e => ∃ m : V ⟶ Lists ρ 𝒩, (sorted ρ 𝒩).Factors m ∧
        m ≫ entries ρ 𝒩 = e ≫ A) := by
    intro S A
    simp only [E, holds_existsOn, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_fst_assoc, factors_graph_id]
  have here : ∀ {S : C} {A : S ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)} (m : S ⟶ Lists ρ 𝒩),
      (sorted ρ 𝒩).Factors m → m ≫ entries ρ 𝒩 = A → E.Factors A := fun m hm h =>
    (hE _).mpr (Locally.here ⟨m, hm, by rw [Category.id_comp, h]⟩)
  let u : Lists ρ 𝒩 ⊗ (𝒩.N ⊗ 𝒩.N) ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) :=
    lift (fst _ _ ≫ entries ρ 𝒩) (snd _ _) ≫ adjoin ρ _
  let P : Subobject (Lists ρ 𝒩 ⊗ (𝒩.N ⊗ 𝒩.N)) := implies ρ
    (pull (fst _ _) (sorted ρ 𝒩) ⊓ pull u (FiniteGraph.functionalLocus ρ 𝒩)) (pull u E)
  have hu : ∀ {S : C} (l : S ⟶ Lists ρ 𝒩) (x : S ⟶ 𝒩.N ⊗ 𝒩.N),
      lift l x ≫ u = lift (l ≫ entries ρ 𝒩) x ≫ adjoin ρ _ := by
    intro S l x
    rw [comp_adjoin, lift_fst_assoc, lift_snd]
  have hP : ∀ {S : C} (l : S ⟶ Lists ρ 𝒩) (x : S ⟶ 𝒩.N ⊗ 𝒩.N), P.Factors (lift l x) ↔
      ∀ ⦃V : C⦄ (e : V ⟶ S), (sorted ρ 𝒩).Factors (e ≫ l) →
        FiniteGraph.IsFunctional ρ 𝒩 (lift ((e ≫ l) ≫ entries ρ 𝒩) (e ≫ x) ≫ adjoin ρ _) →
        E.Factors (lift ((e ≫ l) ≫ entries ρ 𝒩) (e ≫ x) ≫ adjoin ρ _) := by
    intro S l x
    simp only [P, holds_implies, holds_inf, holds_pull, comp_lift, lift_fst, hu,
      FiniteGraph.factors_functionalLocus, and_imp]
  refine (hE _).mp ?_
  have key := (hP l x).mp (ListObject.induction P (fun S x => ?_) (fun S a l ih x => ?_) l x) (𝟙 T)
    (by rwa [Category.id_comp]) (by rwa [Category.id_comp, Category.id_comp])
  · rwa [Category.id_comp, Category.id_comp] at key
  · -- insertion in the empty list
    refine (hP _ x).mpr fun V e _ _ => ?_
    rw [← Category.assoc e, comp_toUnit]
    refine here (lift (e ≫ x) (toUnit V ≫ ListObject.nil ρ 𝒩 _) ≫ ListObject.cons)
      ((sorted_cons _ _).mpr ⟨sorted_nil V, ?_⟩) (cons_entries _ _)
    rw [nil_entries]
    exact Below.empty _
  · -- insertion in `a :: l`
    refine (hP _ x).mpr fun V e hs hf => ?_
    rw [← Category.assoc e, comp_lift] at hs hf ⊢
    rw [cons_entries] at hf ⊢
    have hs' := (sorted_cons _ _).mp hs
    refine NumeralObject.trichotomy ρ ((e ≫ x) ≫ fst _ _) ((e ≫ a) ≫ fst _ _)
      (fun W d hd => ?_) (fun W d hd => ?_) (fun W d hd => ?_)
    · -- `x₁ < a₁`
      have hd' : 𝒩.lt.Factors (lift ((d ≫ e ≫ x) ≫ fst _ _) ((d ≫ e ≫ a) ≫ fst _ _)) := by
        simpa only [Category.assoc] using hd
      refine here (lift (d ≫ e ≫ x) (lift (d ≫ e ≫ a) (d ≫ e ≫ l) ≫ ListObject.cons) ≫
        ListObject.cons) ((sorted_cons _ _).mpr ⟨?_, ?_⟩) ?_
      · have k := holds_precomp hs d
        rwa [← Category.assoc, comp_lift] at k
      · rw [cons_entries]
        have k := hs'.2.reindex d
        rw [← Category.assoc d (e ≫ l)] at k
        exact (k.trans hd').adjoin hd'
      · rw [cons_entries, cons_entries, comp_adjoin, comp_adjoin, ← Category.assoc d (e ≫ l)]
    · -- `x₁ = a₁`
      have hxa : d ≫ e ≫ x = d ≫ e ≫ a := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simpa only [Category.assoc] using hd) ?_
        refine hf d (d ≫ e ≫ a) (d ≫ e ≫ x) ?_ ?_ (by simpa only [Category.assoc] using hd)
        · rw [comp_adjoin, comp_adjoin]
          exact mem_adjoin_of_mem _ (mem_adjoin_self _ _)
        · rw [comp_adjoin]
          exact mem_adjoin_self _ _
      refine here (d ≫ lift (e ≫ a) (e ≫ l) ≫ ListObject.cons) (holds_precomp hs d) ?_
      rw [Category.assoc, cons_entries, comp_adjoin, comp_adjoin, comp_adjoin, hxa]
      exact (adjoin_of_mem (mem_adjoin_self _ _)).symm
    · -- `a₁ < x₁`
      have hd' : 𝒩.lt.Factors (lift ((d ≫ e ≫ a) ≫ fst _ _) ((d ≫ e ≫ x) ≫ fst _ _)) := by
        simpa only [Category.assoc] using hd
      have hf' := hf.reindex 𝒩 d
      rw [comp_adjoin, comp_adjoin, adjoin_comm, ← Category.assoc d (e ≫ l)] at hf' ⊢
      have k := (hP _ _).mp (ih (d ≫ e) (d ≫ e ≫ x)) (𝟙 W)
        (by simpa only [Category.id_comp, Category.assoc] using holds_precomp hs'.1 d)
        (by
          rw [Category.id_comp, Category.id_comp, Category.assoc d e l]
          exact hf'.mono 𝒩 fun U c p hp => by
            rw [comp_adjoin]
            exact mem_adjoin_of_mem _ hp)
      rw [Category.id_comp, Category.id_comp, Category.assoc d e l] at k
      refine (hE _).mpr (((hE _).mp k).map fun U c ⟨m, hm, h⟩ =>
        ⟨lift (c ≫ d ≫ e ≫ a) m ≫ ListObject.cons, (sorted_cons _ _).mpr ⟨hm, ?_⟩, ?_⟩)
      · rw [h]
        refine Below.reindex (Below.adjoin ?_ hd') c
        have k := hs'.2.reindex d
        rwa [← Category.assoc d (e ≫ l)] at k
      · rw [cons_entries, h, ← comp_adjoin]

/-- **Every finite graph is the set of the entries of a sorted list.** -/
theorem exists_sorted {A : T ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)}
    (hA : (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).Factors A) (hf : FiniteGraph.IsFunctional ρ 𝒩 A) :
    Locally T (fun S e => ∃ m : S ⟶ Lists ρ 𝒩, (sorted ρ 𝒩).Factors m ∧
      m ≫ entries ρ 𝒩 = e ≫ A) := by
  let E : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) := existsOn (Lists ρ 𝒩)
    (pull (fst _ _) (sorted ρ 𝒩) ⊓ pull (lift (fst _ _ ≫ entries ρ 𝒩) (snd _ _)) (graph (𝟙 _)))
  have hE : ∀ {S : C} (A : S ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)), E.Factors A ↔
      Locally S (fun V e => ∃ m : V ⟶ Lists ρ 𝒩, (sorted ρ 𝒩).Factors m ∧
        m ≫ entries ρ 𝒩 = e ≫ A) := by
    intro S A
    simp only [E, holds_existsOn, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_fst_assoc, factors_graph_id]
  let R : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ 𝟙_ C) :=
    pull (fst _ _) (implies ρ (FiniteGraph.functionalLocus ρ 𝒩) E)
  have hR : ∀ {S : C} (A : S ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) (γ : S ⟶ 𝟙_ C), R.Factors (lift A γ) ↔
      ∀ ⦃V : C⦄ (e : V ⟶ S), FiniteGraph.IsFunctional ρ 𝒩 (e ≫ A) → E.Factors (e ≫ A) := by
    intro S A γ
    rw [holds_pull, lift_fst, holds_implies]
    simp only [FiniteGraph.factors_functionalLocus]
  refine (hE A).mp ?_
  have key := (hR A (toUnit T)).mp (FinitePower.induction 𝒩 R (fun S γ => ?_)
    (fun S A x γ _ ih => ?_) hA _) (𝟙 T) (by rwa [Category.id_comp])
  · rwa [Category.id_comp] at key
  · refine (hR _ γ).mpr fun V e _ => (hE _).mpr (Locally.here
      ⟨toUnit V ≫ ListObject.nil ρ 𝒩 _, sorted_nil V, ?_⟩)
    rw [nil_entries, Category.id_comp, ← Category.assoc, comp_toUnit]
  · refine (hR _ γ).mpr fun V e hf => (hE _).mpr ?_
    rw [comp_adjoin] at hf ⊢
    have k := (hR A γ).mp ih e (hf.mono 𝒩 fun W d p hp => by
      rw [comp_adjoin]
      exact mem_adjoin_of_mem _ hp)
    refine ((hE _).mp k).bind fun W d ⟨m, hm, h⟩ => ?_
    have hf' := hf.reindex 𝒩 d
    rw [comp_adjoin, ← h] at hf'
    refine (exists_insert hm hf').map fun U c ⟨m', hm', h'⟩ => ⟨m', hm', ?_⟩
    rw [h', h, ← comp_adjoin, Category.assoc]

/-! ## The isomorphism with the finite graphs -/

variable (ρ 𝒩) in
/-- The graph of a sorted list. -/
def toGraph : (sorted ρ 𝒩 : C) ⟶ (FiniteGraph.obj ρ 𝒩).carrier :=
  FiniteGraph.ofCode 𝒩 (A := (sorted ρ 𝒩).arrow ≫ entries ρ 𝒩) (entries_finite _)
    (functional_of_sorted (Subobject.factors_self _))

@[reassoc] theorem toGraph_code :
    toGraph ρ 𝒩 ≫ FiniteGraph.code ρ 𝒩 = (sorted ρ 𝒩).arrow ≫ entries ρ 𝒩 :=
  FiniteGraph.ofCode_code ..

instance mono_toGraph : Mono (toGraph ρ 𝒩) := by
  refine ⟨fun {T} l l' h => (cancel_mono (sorted ρ 𝒩).arrow).mp ?_⟩
  refine eq_of_entries_eq (Subobject.factors_comp_arrow l) (Subobject.factors_comp_arrow l') ?_
  rw [Category.assoc, Category.assoc, ← toGraph_code, ← Category.assoc, h, Category.assoc]

instance isRegularEpi_toGraph : IsRegularEpi (toGraph ρ 𝒩) :=
  (isRegularEpi_iff_locally _).mpr fun T g => by
    refine (exists_sorted (FiniteGraph.code_finite 𝒩 g) (FiniteGraph.code_functional 𝒩 g)).map
      fun S e ⟨m, hm, h⟩ =>
        ⟨(sorted ρ 𝒩).factorThru m hm, (cancel_mono (FiniteGraph.code ρ 𝒩)).mp ?_⟩
    rw [Category.assoc, toGraph_code, ← Category.assoc, Subobject.factorThru_arrow, h,
      Category.assoc]

instance isIso_toGraph : IsIso (toGraph ρ 𝒩) := isIso_of_mono_of_strongEpi _

variable (ρ 𝒩) in
/-- **The sorted lists, ordered by inclusion of their entries.** -/
def obj : OmegaCat ρ := (FiniteGraph.obj ρ 𝒩).induced (toGraph ρ 𝒩)

theorem relates_iff (l l' : T ⟶ (obj ρ 𝒩).carrier) :
    (obj ρ 𝒩).relates l l' ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ l ≫ (sorted ρ 𝒩).arrow ≫ entries ρ 𝒩) →
        Mem ρ p (e ≫ l' ≫ (sorted ρ 𝒩).arrow ≫ entries ρ 𝒩) := by
  refine (OmegaCat.induced_relates _ (toGraph ρ 𝒩) l l').trans ?_
  rw [FiniteGraph.relates_iff]
  simp only [Category.assoc, toGraph_code]

variable (ρ 𝒩) in
/-- **Finite graphs are represented canonically by sorted lists** (Definition 30.1): the object
of sorted lists without repeated first coordinate is isomorphic to `FG`, as ordered objects. -/
def iso : obj ρ 𝒩 ≅ FiniteGraph.obj ρ 𝒩 where
  hom := (FiniteGraph.obj ρ 𝒩).inductionMap (toGraph ρ 𝒩)
  inv := OmegaFunctor.ofArrow (inv (toGraph ρ 𝒩)) (by
    intro T a b h
    refine (OmegaCat.induced_relates _ (toGraph ρ 𝒩) _ _).mpr ?_
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using h)
  hom_inv_id := OmegaFunctor.ext (IsIso.hom_inv_id (toGraph ρ 𝒩))
  inv_hom_id := OmegaFunctor.ext (IsIso.inv_hom_id (toGraph ρ 𝒩))

theorem iso_hom_code : (iso ρ 𝒩).hom.arrow ≫ FiniteGraph.code ρ 𝒩 =
    (sorted ρ 𝒩).arrow ≫ entries ρ 𝒩 := toGraph_code

/-! ## Normalization -/

variable (ρ 𝒩) in
/-- The finite set of the entries of a list. -/
def toCodes : Lists ρ 𝒩 ⟶ FiniteGraph.Codes ρ 𝒩 :=
  (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).factorThru (entries ρ 𝒩) (by
    simpa only [Category.id_comp] using entries_finite (𝟙 (Lists ρ 𝒩)))

@[reassoc (attr := simp)] theorem toCodes_arrow :
    toCodes ρ 𝒩 ≫ (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).arrow = entries ρ 𝒩 := Subobject.factorThru_arrow ..

instance isRegularEpi_toCodes : IsRegularEpi (toCodes ρ 𝒩) := by
  refine (isRegularEpi_iff_locally _).mpr fun T c => ?_
  let R : Subobject (Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) ⊗ 𝟙_ C) := existsOn (Lists ρ 𝒩)
    (pull (lift (fst _ _ ≫ entries ρ 𝒩) (snd _ _ ≫ fst _ _)) (graph (𝟙 _)))
  have hR : ∀ {S : C} (A : S ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N)) (γ : S ⟶ 𝟙_ C), R.Factors (lift A γ) ↔
      Locally S (fun V e => ∃ m : V ⟶ Lists ρ 𝒩, m ≫ entries ρ 𝒩 = e ≫ A) := by
    intro S A γ
    simp only [R, holds_existsOn, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst,
      factors_graph_id]
  have k := (hR (c ≫ (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).arrow) (toUnit T)).mp (FinitePower.induction 𝒩 R
    (fun S γ => (hR _ γ).mpr (Locally.here ⟨toUnit S ≫ ListObject.nil ρ 𝒩 _, by
      rw [nil_entries, Category.id_comp]⟩))
    (fun S A x γ _ ih => (hR _ γ).mpr (((hR _ γ).mp ih).map fun V e ⟨m, hm⟩ =>
      ⟨lift (e ≫ x) m ≫ ListObject.cons, by rw [cons_entries, hm, comp_adjoin]⟩))
    (Subobject.factors_comp_arrow c) _)
  refine k.map fun S e ⟨m, hm⟩ => ⟨m, (cancel_mono (finite ρ (𝒩.N ⊗ 𝒩.N) 𝒩).arrow).mp ?_⟩
  rw [Category.assoc, toCodes_arrow, hm, Category.assoc]

variable (ρ 𝒩) in
/-- **Normalization**: a valid list is sorted, and an invalid list is replaced by the empty one. -/
def normalize : Lists ρ 𝒩 ⟶ (sorted ρ 𝒩 : C) :=
  toCodes ρ 𝒩 ≫ Truth.retraction (FiniteGraph.isDecidable_functional 𝒩) (FiniteGraph.empty ρ 𝒩) ≫
    inv (toGraph ρ 𝒩)

/-- Normalization is a regular epimorphism. -/
instance isRegularEpi_normalize : IsRegularEpi (normalize ρ 𝒩) := by
  unfold normalize
  infer_instance

/-- Normalization keeps the entries of a valid list. -/
theorem normalize_entries {l : T ⟶ Lists ρ 𝒩}
    (hl : FiniteGraph.IsFunctional ρ 𝒩 (l ≫ entries ρ 𝒩)) :
    (l ≫ normalize ρ 𝒩 ≫ (sorted ρ 𝒩).arrow) ≫ entries ρ 𝒩 = l ≫ entries ρ 𝒩 := by
  have hc : (FiniteGraph.functional ρ 𝒩).Factors (l ≫ toCodes ρ 𝒩) :=
    (FiniteGraph.factors_functional 𝒩 _).mpr (by rwa [Category.assoc, toCodes_arrow])
  have h : l ≫ toCodes ρ 𝒩 ≫ Truth.retraction (FiniteGraph.isDecidable_functional 𝒩)
      (FiniteGraph.empty ρ 𝒩) = (FiniteGraph.functional ρ 𝒩).factorThru _ hc := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ Truth.retraction _ _) (Subobject.factorThru_arrow _ _ hc).symm).trans ?_
    rw [Category.assoc, Truth.arrow_retraction, Category.comp_id]
  rw [Category.assoc, Category.assoc, ← toGraph_code, normalize]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% h, FiniteGraph.code, Subobject.factorThru_arrow_assoc, Category.assoc,
    toCodes_arrow]

/-- A sorted list is its own normal form. -/
theorem arrow_normalize : (sorted ρ 𝒩).arrow ≫ normalize ρ 𝒩 = 𝟙 _ := by
  refine (cancel_mono (sorted ρ 𝒩).arrow).mp (eq_of_entries_eq
    (Subobject.factors_comp_arrow _) (Subobject.factors_comp_arrow _) ?_)
  have k := normalize_entries (functional_of_sorted (Subobject.factors_self (sorted ρ 𝒩)))
  simpa only [Category.assoc, Category.id_comp] using k

/-- An invalid list is replaced by the empty list. -/
theorem normalize_invalid {l : T ⟶ Lists ρ 𝒩}
    (hl : (Truth.neg ρ (FiniteGraph.functional ρ 𝒩)).Factors (l ≫ toCodes ρ 𝒩)) :
    l ≫ normalize ρ 𝒩 ≫ (sorted ρ 𝒩).arrow = toUnit T ≫ ListObject.nil ρ 𝒩 _ := by
  refine eq_of_entries_eq (by
    rw [← Category.assoc]; exact Subobject.factors_comp_arrow _) (sorted_nil T) ?_
  rw [Category.assoc, Category.assoc, ← toGraph_code, normalize, nil_entries]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc l, FiniteGraph.code, ← Category.assoc (Truth.retraction _ _),
    ← Category.assoc (l ≫ _), ← Category.assoc (l ≫ _), Truth.retraction_of_neg _ _ hl]
  have k : FiniteGraph.empty ρ 𝒩 ≫ FiniteGraph.code ρ 𝒩 = empty ρ (𝒩.N ⊗ 𝒩.N) :=
    FiniteGraph.ofCode_code 𝒩 _ _
  simpa only [Category.assoc, FiniteGraph.code] using congrArg (fun t => toUnit T ≫ t) k

end SortedGraph

end EffectiveDomainTheory
