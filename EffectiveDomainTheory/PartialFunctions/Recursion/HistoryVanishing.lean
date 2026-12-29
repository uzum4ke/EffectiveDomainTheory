import EffectiveDomainTheory.PartialFunctions.Recursion.HistoryEquations
import EffectiveDomainTheory.Foundations.ListOperations

/-!
# Vanishing at a sum, on complete histories (§34.5, Lemma 34.15)

Let `f : X + (U + V) ⇀ Y + (U + V)`, and let `g : (X + U) + V ⇀ (Y + U) + V` be the same partial
map with the other bracketing (`regroup`). The inner trace `Tr^V(g) : X + U ⇀ Y + U` is traced
again over `U`.

Each visited state of a history of `f` is labelled by its coproduct tag. **The finite history is cut
at its successive visits to `U`.**

* Each intervening finite block through `V` is exactly an inner traced call. So a history of `f` is
  an inner history, with a result in `Y + U`, followed by visits to `U`, each with the next inner
  history (`Visits`, `valid_cut_iff`). Empty `V`-blocks and immediate returns are retained.
* The list of visits is an outer history of `Tr^V(g)` through `U`, and conversely every inner call
  of an outer history is replaced by its finite block (`rest_of_visits`, `exists_visits`).
* Concatenation and cutting are inverse finite-list operations, so this gives the witness maps in
  both directions (`valid_outer`, `exists_valid_inner`, `exists_vanishingIso`), and hence
  **vanishing at `U + V`** (`traceMap_sum`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T W X X' Y Y' Z Γ Δ : C}

namespace TraceHistory

open FiniteReturns
open FinitePower (Mem mem_classify)
open PartialMapClassifier (bind bind_value unit_bind bind_unit)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} {U V : C}

/-! ## The rest of a history after its first transition -/

section Rest

variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- The transitions of `f` from the interface, with a given result of the first transition. -/
def continuation : (Y ⨿ U) ⨿ U ⟶ (L (Y ⨿ U)).obj :=
  coprod.desc (L (Y ⨿ U)).defined (coprod.inr ≫ f)

/-- The list `l` is the rest of a history of `f` to `y`, when its first transition has the result
`z : Y + U`. -/
abbrev Rest (z : T ⟶ Y ⨿ U) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y) : Prop :=
  Valid (continuation f) (z ≫ coprod.inl) l y

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inl_continuation (z : T ⟶ Y ⨿ U) :
    (z ≫ coprod.inl) ≫ continuation f = z ≫ (L (Y ⨿ U)).defined := by
  rw [continuation, Category.assoc, coprod.inl_desc]

theorem rest_nil (z : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    Rest f z (toUnit T ≫ ListObject.nil ρ 𝒩 U) y ↔ z = y ≫ coprod.inl := by
  rw [Rest, valid_nil, Exits, inl_continuation, cancel_mono]

theorem rest_cons (z : T ⟶ Y ⨿ U) (u : T ⟶ U) (l : T ⟶ ListObject.obj ρ 𝒩 U) (y : T ⟶ Y) :
    Rest f z (lift u l ≫ ListObject.cons) y ↔
      z = u ≫ coprod.inr ∧ Valid f (u ≫ coprod.inr) l y := by
  rw [Rest, valid_cons, Enters, inl_continuation, cancel_mono]
  refine and_congr_right fun _ => valid_congr ?_ ?_
  · rw [continuation, coprod.inr_desc]
  · rw [continuation, Category.assoc, coprod.inr_desc, Category.assoc]

/-- A history is its first transition with the rest. -/
theorem valid_iff_rest {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y} :
    Valid f w l y ↔ ∃ z : T ⟶ Y ⨿ U, w ≫ f = z ≫ (L (Y ⨿ U)).defined ∧ Rest f z l y := by
  have key : ∀ z : T ⟶ Y ⨿ U, w ≫ f = z ≫ (L (Y ⨿ U)).defined →
      (Valid f w l y ↔ Rest f z l y) := fun z hz =>
    valid_congr (by rw [continuation, coprod.inr_desc]) (by rw [inl_continuation, hz])
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h.defined
    exact ⟨z, hz, (key z hz).mp h⟩
  · rintro ⟨z, hz, h⟩
    exact (key z hz).mpr h

end Rest

/-! ## The two bracketings -/

section Regroup

variable (X U V) in
/-- `(X + U) + V → X + (U + V)`. -/
def assocHom : (X ⨿ U) ⨿ V ⟶ X ⨿ (U ⨿ V) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inl ≫ coprod.inr)) (coprod.inr ≫ coprod.inr)

variable (X U V) in
/-- `X + (U + V) → (X + U) + V`. -/
def assocInv : X ⨿ (U ⨿ V) ⟶ (X ⨿ U) ⨿ V :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc (coprod.inr ≫ coprod.inl) coprod.inr)

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
@[reassoc] theorem assocHom_inv : assocHom X U V ≫ assocInv X U V = 𝟙 _ := by
  refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
    simp only [assocHom, assocInv, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc, Category.assoc, Category.comp_id]

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
@[reassoc] theorem assocInv_hom : assocInv X U V ≫ assocHom X U V = 𝟙 _ := by
  refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
    simp only [assocHom, assocInv, coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc, Category.assoc, Category.comp_id]

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem assocHom_left (x : T ⟶ X) :
    ((x ≫ coprod.inl) ≫ coprod.inl) ≫ assocHom X U V = x ≫ coprod.inl := by
  simp only [assocHom, coprod.inl_desc, Category.assoc]

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem assocHom_middle (u : T ⟶ U) :
    ((u ≫ coprod.inr) ≫ coprod.inl) ≫ assocHom X U V = (u ≫ coprod.inl) ≫ coprod.inr := by
  simp only [assocHom, coprod.inl_desc, coprod.inr_desc, Category.assoc]

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem assocHom_right (v : T ⟶ V) :
    (v ≫ coprod.inr) ≫ assocHom X U V = (v ≫ coprod.inr) ≫ coprod.inr := by
  simp only [assocHom, coprod.inr_desc, Category.assoc]

variable (hD : IsDominance ρ σ) (f : X ⨿ (U ⨿ V) ⟶ (L (Y ⨿ (U ⨿ V))).obj)

/-- `f` as a partial map `(X + U) + V ⇀ (Y + U) + V`. -/
def regroup : (X ⨿ U) ⨿ V ⟶ (L ((Y ⨿ U) ⨿ V)).obj :=
  (assocHom X U V ≫ f) ≫ bind hD L (assocInv Y U V ≫ (L ((Y ⨿ U) ⨿ V)).defined)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem regroup_value (w : T ⟶ (X ⨿ U) ⨿ V) (z : T ⟶ (Y ⨿ U) ⨿ V) :
    w ≫ regroup hD f = z ≫ (L ((Y ⨿ U) ⨿ V)).defined ↔
      (w ≫ assocHom X U V) ≫ f = (z ≫ assocHom Y U V) ≫ (L (Y ⨿ (U ⨿ V))).defined := by
  rw [regroup, ← Category.assoc, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z', hz', h⟩
    have h : z' ≫ assocInv Y U V = z := (cancel_mono _).mp ((Category.assoc ..).trans h)
    rw [hz', ← h, Category.assoc z', assocInv_hom, Category.comp_id]
  · intro h
    exact ⟨_, h, by rw [Category.assoc, assocHom_inv_assoc]⟩

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `g` leaves the inner interface at the result `z : Y + U`. -/
theorem exits_regroup (w : T ⟶ (X ⨿ U) ⨿ V) (z : T ⟶ Y ⨿ U) :
    Exits (regroup hD f) w z ↔ (w ≫ assocHom X U V) ≫ f =
      ((z ≫ coprod.inl) ≫ assocHom Y U V) ≫ (L (Y ⨿ (U ⨿ V))).defined :=
  regroup_value hD f w _

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `g` exits to `Y` where `f` exits. -/
theorem exits_regroup_left (w : T ⟶ (X ⨿ U) ⨿ V) (y : T ⟶ Y) :
    Exits (regroup hD f) w (y ≫ coprod.inl) ↔ Exits f (w ≫ assocHom X U V) y := by
  rw [exits_regroup, assocHom_left]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `g` exits to `U` where `f` visits `U`. -/
theorem exits_regroup_right (w : T ⟶ (X ⨿ U) ⨿ V) (u : T ⟶ U) :
    Exits (regroup hD f) w (u ≫ coprod.inr) ↔
      Enters f (w ≫ assocHom X U V) (u ≫ coprod.inl) := by
  rw [exits_regroup, assocHom_middle]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `g` enters `V` where `f` visits `V`. -/
theorem enters_regroup (w : T ⟶ (X ⨿ U) ⨿ V) (v : T ⟶ V) :
    Enters (regroup hD f) w v ↔ Enters f (w ≫ assocHom X U V) (v ≫ coprod.inr) := by
  rw [Enters, regroup_value, assocHom_right]

end Regroup

/-! ## Visits to `U`, with the inner histories between them -/

section Visits

variable (g : (X ⨿ U) ⨿ V ⟶ (L ((Y ⨿ U) ⨿ V)).obj)

variable (Y U) in
/-- No visit: `{(z, y) | z = inl y}`. -/
def visitsZero : Subobject (((Y ⨿ U) ⊗ Y) ⊗ 𝟙_ C) :=
  equalizerSubobject (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ coprod.inl)

variable (𝒩) in
/-- `{(z', (z, y), ((u, b), R))}` such that `z = inr u`, `b` is an inner history from `u` to `z'`
and `(z', y) ∈ R`. -/
def visitsBody : Subobject ((Y ⨿ U) ⊗ (((Y ⨿ U) ⊗ Y) ⊗
    ((U ⊗ ListObject.obj ρ 𝒩 V) ⊗ Power (Ω := Ω) ((Y ⨿ U) ⊗ Y)))) :=
  equalizerSubobject (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ coprod.inr) ⊓
    (validLocus g (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ coprod.inr ≫ coprod.inl)
      (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _) ⊓
    pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _ ≫ snd _ _))
      (Family.universal ρ ((Y ⨿ U) ⊗ Y)))

variable (𝒩) in
/-- The relation between the first result and the output, by recursion on the visits. -/
def visitsRel : ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V) ⟶
    Power (Ω := Ω) ((Y ⨿ U) ⊗ Y) :=
  ListObject.rec (classify ρ (visitsZero Y U)) (classify ρ (existsOn (Y ⨿ U) (visitsBody 𝒩 g)))

variable (𝒩) in
/-- The object of visits `{(r, (z, y))}`. -/
def visits : Subobject (ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V) ⊗ ((Y ⨿ U) ⊗ Y)) :=
  pull (lift (snd _ _) (fst _ _ ≫ visitsRel 𝒩 g)) (Family.universal ρ ((Y ⨿ U) ⊗ Y))

/-- **`r` is the list of the visits to `U` after the result `z`, each with its inner history, and
the last result is `y`.** -/
abbrev Visits (r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)) (z : T ⟶ Y ⨿ U)
    (y : T ⟶ Y) : Prop := (visits 𝒩 g).Factors (lift r (lift z y))

theorem visits_iff_mem (r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V))
    (z : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    Visits g r z y ↔ Mem ρ (lift z y) (r ≫ visitsRel 𝒩 g) := by
  refine (holds_pull ..).trans ?_
  rw [comp_lift, lift_snd, lift_fst_assoc]

theorem visits_nil (z : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    Visits g (toUnit T ≫ ListObject.nil ρ 𝒩 _) z y ↔ z = y ≫ coprod.inl := by
  rw [visits_iff_mem, visitsRel, Category.assoc, ListObject.rec_nil, mem_classify]
  refine (equalizerSubobject_factors_iff ..).trans ?_
  components

/-- A visit to `u` with the block `b` is an inner traced call, with the next result `z'`. -/
theorem visits_cons (u : T ⟶ U) (b : T ⟶ ListObject.obj ρ 𝒩 V)
    (r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)) (z : T ⟶ Y ⨿ U) (y : T ⟶ Y) :
    Visits g (lift (lift u b) r ≫ ListObject.cons) z y ↔ z = u ≫ coprod.inr ∧
      ∃ z' : T ⟶ Y ⨿ U, Valid g ((u ≫ coprod.inr) ≫ coprod.inl) b z' ∧ Visits g r z' y := by
  rw [visits_iff_mem, visitsRel, ListObject.rec_cons, mem_classify]
  refine (factors_existsOn_of_unique _ (fun S x z₁ z₂ h₁ h₂ => ?_) _).trans ?_
  · have k₁ := (holds_inf ..).mp ((holds_inf ..).mp h₁).2
    have k₂ := (holds_inf ..).mp ((holds_inf ..).mp h₂).2
    have v₁ := (factors_validLocus ..).mp k₁.1
    have v₂ := (factors_validLocus ..).mp k₂.1
    simp only [lift_fst, lift_snd_assoc] at v₁ v₂
    exact (valid_unique v₁ v₂).2
  · rw [← exists_and_left]
    refine exists_congr fun z' => (holds_inf ..).trans (and_congr ?_
      ((holds_inf ..).trans (and_congr ?_ ?_)))
    · rw [equalizerSubobject_factors_iff]
      components
    · rw [factors_validLocus]
      components
    · rw [visits_iff_mem, visitsRel, holds_pull]
      simp only [comp_lift, lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc]

variable {g}

theorem Visits.comp {r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)} {z : T ⟶ Y ⨿ U}
    {y : T ⟶ Y} (h : Visits g r z y) (e : S ⟶ T) : Visits g (e ≫ r) (e ≫ z) (e ≫ y) := by
  have k := holds_precomp h e
  rwa [comp_lift, comp_lift] at k

end Visits

/-! ## Concatenation of the blocks -/

section Concatenation

variable (hD : IsDominance ρ σ) (f : X ⨿ (U ⨿ V) ⟶ (L (Y ⨿ (U ⨿ V))).obj)

/-- **An inner history followed by the rest of a history of `f`** is a history of `f`. -/
theorem valid_append {w : T ⟶ (X ⨿ U) ⨿ V} {b : T ⟶ ListObject.obj ρ 𝒩 V} {z : T ⟶ Y ⨿ U}
    (h : Valid (regroup hD f) w b z) {t : T ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)} {y : T ⟶ Y}
    (h' : Rest f ((z ≫ coprod.inl) ≫ assocHom Y U V) t y) :
    Valid f (w ≫ assocHom X U V)
      (lift (b ≫ ListObject.map coprod.inr) t ≫ ListObject.append) y := by
  let a : ListObject.obj ρ 𝒩 V ⊗ (((X ⨿ U) ⨿ V) ⊗ T) ⟶ ListObject.obj ρ 𝒩 (U ⨿ V) :=
    lift (fst _ _ ≫ ListObject.map coprod.inr) (snd _ _ ≫ snd _ _ ≫ t) ≫ ListObject.append
  have ha : ∀ {S : C} (b : S ⟶ ListObject.obj ρ 𝒩 V) (w : S ⟶ (X ⨿ U) ⨿ V) (e : S ⟶ T),
      lift b (lift w e) ≫ a =
        lift (b ≫ ListObject.map coprod.inr) (e ≫ t) ≫ ListObject.append := by
    intro S b w e
    rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd_assoc]
  have hQ : ∀ {S : C} (b : S ⟶ ListObject.obj ρ 𝒩 V) (w : S ⟶ (X ⨿ U) ⨿ V) (e : S ⟶ T),
      (validLocus f (snd _ _ ≫ fst _ _ ≫ assocHom X U V) a (snd _ _ ≫ snd _ _ ≫ y)).Factors
        (lift b (lift w e)) ↔ Valid f (w ≫ assocHom X U V)
          (lift (b ≫ ListObject.map coprod.inr) (e ≫ t) ≫ ListObject.append) (e ≫ y) := by
    intro S b w e
    rw [factors_validLocus, ha]
    simp only [lift_snd_assoc, lift_fst_assoc]
  have k := (hQ _ _ _).mp (Valid.induct (𝟙 _)
    (validLocus f (snd _ _ ≫ fst _ _ ≫ assocHom X U V) a (snd _ _ ≫ snd _ _ ≫ y))
    (fun S e w h => ?_) (fun S e w v b h _ ih => ?_) (s := w) (l := b)
    (by rwa [Category.comp_id]))
  · simpa only [Category.id_comp] using k
  · rw [Category.comp_id, exits_regroup] at h
    rw [hQ, ListObject.nil_map, ListObject.nil_append, valid_iff_rest]
    refine ⟨_, h, ?_⟩
    have i := h'.comp e
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at i
    exact i
  · rw [Category.comp_id, enters_regroup] at h
    have i := (hQ _ _ _).mp (ih (𝟙 S) (v ≫ coprod.inr) (by
      rw [Category.comp_id, Category.id_comp]))
    rw [Category.id_comp, Category.id_comp, assocHom_right] at i
    rw [hQ, ListObject.cons_map, ListObject.cons_append, valid_cons]
    exact ⟨h, i⟩

/-- The visits with their inner histories are concatenated to the rest of a history of `f`. -/
theorem rest_join {r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)} {z : T ⟶ Y ⨿ U}
    {y : T ⟶ Y} (h : Visits (regroup hD f) r z y) :
    Rest f ((z ≫ coprod.inl) ≫ assocHom Y U V) (r ≫ ListObject.joinVisits ρ 𝒩 U V) y := by
  have hQ : ∀ {S : C} (r : S ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V))
      (z : S ⟶ Y ⨿ U) (y : S ⟶ Y),
      (validLocus (continuation f) (snd _ _ ≫ fst _ _ ≫ coprod.inl ≫ assocHom Y U V ≫ coprod.inl)
        (fst _ _ ≫ ListObject.joinVisits ρ 𝒩 U V) (snd _ _ ≫ snd _ _)).Factors
          (lift r (lift z y)) ↔
        Rest f ((z ≫ coprod.inl) ≫ assocHom Y U V) (r ≫ ListObject.joinVisits ρ 𝒩 U V) y := by
    intro S r z y
    rw [factors_validLocus, Rest]
    components
  refine (hQ r z y).mp (ListObject.induction_imp (visits 𝒩 (regroup hD f)) _ ?_ ?_ r _ h)
  · intro S γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    obtain rfl := (visits_nil _ _ _).mp h
    rw [hQ, ListObject.joinVisits_nil, rest_nil, assocHom_left]
  · intro S w r ih γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    obtain ⟨u, b, rfl⟩ := exists_eq_lift w
    obtain ⟨rfl, z', hb, hr⟩ := (visits_cons _ _ _ _ _ _).mp h
    have i := (hQ _ _ _).mp (ih (𝟙 S) (lift z' y) (by rwa [Category.id_comp]))
    rw [Category.id_comp] at i
    have k := valid_append hD f hb i
    rw [assocHom_middle] at k
    rw [hQ, ListObject.joinVisits_cons, rest_cons]
    exact ⟨assocHom_middle u, k⟩

/-- **Concatenation** of an inner history and the visits after it gives a history of `f`. -/
theorem valid_join {w : T ⟶ (X ⨿ U) ⨿ V} {b : T ⟶ ListObject.obj ρ 𝒩 V} {z : T ⟶ Y ⨿ U}
    (h : Valid (regroup hD f) w b z) {r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)}
    {y : T ⟶ Y} (h' : Visits (regroup hD f) r z y) :
    Valid f (w ≫ assocHom X U V) (lift b r ≫ ListObject.join ρ 𝒩 U V) y := by
  rw [ListObject.lift_join]
  exact valid_append hD f h (rest_join hD f h')

/-- The visits with their blocks are determined by the first result. -/
theorem visits_unique {r r' : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)}
    {z : T ⟶ Y ⨿ U} {y y' : T ⟶ Y} (h : Visits (regroup hD f) r z y)
    (h' : Visits (regroup hD f) r' z y') : r = r' := by
  have k := (valid_unique (rest_join hD f h) (rest_join hD f h')).1
  have k := congrArg (fun t => (t ≫ ListObject.cut ρ 𝒩 U V) ≫ snd _ _) k
  simp only [ListObject.joinVisits_cut, lift_snd] at k
  exact k

end Concatenation

/-! ## Cutting at the visits to `U` -/

section Cutting

variable (hD : IsDominance ρ σ) (f : X ⨿ (U ⨿ V) ⟶ (L (Y ⨿ (U ⨿ V))).obj)

/-- **Cutting a history of `f` at its successive visits to `U`**: the first block is an inner
history, and the others are the inner histories after the visits. -/
theorem exists_of_cut {w : T ⟶ (X ⨿ U) ⨿ V} {t : T ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)} {y : T ⟶ Y}
    (h : Valid f (w ≫ assocHom X U V) t y) : ∃ z : T ⟶ Y ⨿ U,
      Valid (regroup hD f) w (t ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _) z ∧
        Visits (regroup hD f) (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) z y := by
  let P : Subobject ((Y ⨿ U) ⊗ (ListObject.obj ρ 𝒩 (U ⨿ V) ⊗ (((X ⨿ U) ⨿ V) ⊗ T))) :=
    validLocus (regroup hD f) (snd _ _ ≫ snd _ _ ≫ fst _ _)
        (snd _ _ ≫ fst _ _ ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _) (fst _ _) ⊓
      pull (lift (snd _ _ ≫ fst _ _ ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _)
        (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ y))) (visits 𝒩 (regroup hD f))
  have hP : ∀ {S : C} (z : S ⟶ Y ⨿ U) (t : S ⟶ ListObject.obj ρ 𝒩 (U ⨿ V))
      (w : S ⟶ (X ⨿ U) ⨿ V) (e : S ⟶ T), P.Factors (lift z (lift t (lift w e))) ↔
        Valid (regroup hD f) w (t ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _) z ∧
          Visits (regroup hD f) (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) z (e ≫ y) := by
    intro S z t w e
    refine (holds_inf ..).trans (and_congr ?_ ?_)
    · rw [factors_validLocus]
      components
    · rw [holds_pull]
      simp only [comp_lift, lift_fst, lift_fst_assoc, lift_snd_assoc]
  have hQ : ∀ {S : C} (t : S ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)) (w : S ⟶ (X ⨿ U) ⨿ V)
      (e : S ⟶ T), (existsOn _ P).Factors (lift t (lift w e)) ↔ ∃ z : S ⟶ Y ⨿ U,
        Valid (regroup hD f) w (t ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _) z ∧
          Visits (regroup hD f) (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) z (e ≫ y) := by
    intro S t w e
    rw [factors_existsOn_of_unique]
    · exact exists_congr fun z => hP z t w e
    · intro S x z₁ z₂ h₁ h₂
      obtain ⟨t, x, rfl⟩ := exists_eq_lift x
      obtain ⟨w, e, rfl⟩ := exists_eq_lift x
      exact (valid_unique ((hP ..).mp h₁).1 ((hP ..).mp h₂).1).2
  -- The two components of a cut list.
  have fst_cut : ∀ {S : C} {t : S ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)} {b : S ⟶ ListObject.obj ρ 𝒩 V}
      {r : S ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)},
      t ≫ ListObject.cut ρ 𝒩 U V = lift b r →
        t ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _ = b ∧ t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _ = r :=
    fun h => ⟨by rw [← Category.assoc, h, lift_fst], by rw [← Category.assoc, h, lift_snd]⟩
  have k := (hQ _ _ _).mp (Valid.induct (assocHom X U V) (existsOn _ P) (fun S e w h => ?_)
    (fun S e w c t h _ ih => ?_) (s := w) (l := t) h)
  · simpa only [Category.id_comp] using k
  · obtain ⟨h₁, h₂⟩ := fst_cut (ListObject.cut_nil (T := S) (ρ := ρ) (𝒩 := 𝒩) (U := U) (V := V))
    refine (hQ _ _ _).mpr ⟨(e ≫ y) ≫ coprod.inl, ?_, ?_⟩
    · rw [h₁, valid_nil, exits_regroup_left]
      exact h
    · rw [h₂, visits_nil]
  · refine (FiniteSums.coprod_isDisjointUnion ρ U V).cases c (fun S' e' u hu => ?_)
      (fun S' e' v hv => ?_)
    · obtain ⟨b, r, hbr⟩ := exists_eq_lift ((e' ≫ t) ≫ ListObject.cut ρ 𝒩 U V)
      obtain ⟨z', hz, hr⟩ := (hQ _ _ _).mp (ih e' ((u ≫ coprod.inr) ≫ coprod.inl) (by
        rw [assocHom_middle, hu]))
      rw [(fst_cut hbr).1] at hz
      rw [(fst_cut hbr).2] at hr
      have k := h.comp e'
      rw [hu, ← Category.assoc] at k
      obtain ⟨h₁, h₂⟩ := fst_cut (ListObject.cut_cons_inl u (e' ≫ t) hbr)
      rw [comp_lift, ← Category.assoc, comp_lift, comp_lift, hu]
      refine (hQ _ _ _).mpr ⟨u ≫ coprod.inr, ?_, ?_⟩
      · rw [h₁, valid_nil, exits_regroup_right]
        exact k
      · rw [h₂, visits_cons]
        exact ⟨rfl, z', hz, hr⟩
    · obtain ⟨b, r, hbr⟩ := exists_eq_lift ((e' ≫ t) ≫ ListObject.cut ρ 𝒩 U V)
      obtain ⟨z', hz, hr⟩ := (hQ _ _ _).mp (ih e' (v ≫ coprod.inr) (by
        rw [assocHom_right, hv]))
      rw [(fst_cut hbr).1] at hz
      rw [(fst_cut hbr).2] at hr
      have k := h.comp e'
      rw [hv, ← Category.assoc] at k
      obtain ⟨h₁, h₂⟩ := fst_cut (ListObject.cut_cons_inr v (e' ≫ t) hbr)
      rw [comp_lift, ← Category.assoc, comp_lift, comp_lift, hv]
      refine (hQ _ _ _).mpr ⟨z', ?_, ?_⟩
      · rw [h₁, valid_cons, enters_regroup]
        exact ⟨k, hz⟩
      · rw [h₂]
        exact hr

/-- **A history of `f` is an inner history followed by visits to `U` with inner histories**, along
the inverse finite-list operations of cutting and concatenation. -/
theorem valid_cut_iff {w : T ⟶ (X ⨿ U) ⨿ V} {t : T ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)} {y : T ⟶ Y} :
    Valid f (w ≫ assocHom X U V) t y ↔ ∃ z : T ⟶ Y ⨿ U,
      Valid (regroup hD f) w (t ≫ ListObject.cut ρ 𝒩 U V ≫ fst _ _) z ∧
        Visits (regroup hD f) (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) z y := by
  refine ⟨exists_of_cut hD f, fun ⟨z, h, h'⟩ => ?_⟩
  have k := valid_join hD f h h'
  rwa [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, ListObject.cut_join] at k

end Cutting

/-! ## The outer history -/

section Outer

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **The list of visits is the rest of an outer history** of the inner trace. -/
theorem rest_of_visits (g : (X ⨿ U) ⨿ V ⟶ (L ((Y ⨿ U) ⨿ V)).obj)
    {r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V)} {z : T ⟶ Y ⨿ U} {y : T ⟶ Y}
    (h : Visits g r z y) :
    Rest (traceMap hD hb hN g) z (r ≫ ListObject.map (fst U (ListObject.obj ρ 𝒩 V))) y := by
  have hQ : ∀ {S : C} (r : S ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V))
      (z : S ⟶ Y ⨿ U) (y : S ⟶ Y),
      (validLocus (continuation (traceMap hD hb hN g)) (snd _ _ ≫ fst _ _ ≫ coprod.inl)
        (fst _ _ ≫ ListObject.map (fst U (ListObject.obj ρ 𝒩 V))) (snd _ _ ≫ snd _ _)).Factors
          (lift r (lift z y)) ↔ Rest (traceMap hD hb hN g) z
            (r ≫ ListObject.map (fst U (ListObject.obj ρ 𝒩 V))) y := by
    intro S r z y
    rw [factors_validLocus, Rest]
    components
  refine (hQ r z y).mp (ListObject.induction_imp (visits 𝒩 g) _ ?_ ?_ r _ h)
  · intro S γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    rw [hQ, ListObject.nil_map, rest_nil]
    exact (visits_nil _ _ _).mp h
  · intro S w r ih γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    obtain ⟨u, b, rfl⟩ := exists_eq_lift w
    obtain ⟨rfl, z', hb', hr⟩ := (visits_cons _ _ _ _ _ _).mp h
    have i := (hQ _ _ _).mp (ih (𝟙 S) (lift z' y) (by rwa [Category.id_comp]))
    rw [Category.id_comp] at i
    rw [hQ, ListObject.cons_map, lift_fst, rest_cons, valid_iff_rest]
    exact ⟨rfl, z', (traceMap_iff hD hb hN g _ _).mpr ⟨b, hb'⟩, i⟩

variable (f : X ⨿ (U ⨿ V) ⟶ (L (Y ⨿ (U ⨿ V))).obj)

/-- **Every inner call of an outer history is replaced by its finite block.** -/
theorem exists_visits {l : T ⟶ ListObject.obj ρ 𝒩 U} {z : T ⟶ Y ⨿ U} {y : T ⟶ Y}
    (h : Rest (traceMap hD hb hN (regroup hD f)) z l y) :
    ∃ r : T ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V),
      Visits (regroup hD f) r z y ∧ r ≫ ListObject.map (fst _ _) = l := by
  let P : Subobject (ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V) ⊗
      (ListObject.obj ρ 𝒩 U ⊗ ((Y ⨿ U) ⊗ Y))) :=
    pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (visits 𝒩 (regroup hD f)) ⊓
      equalizerSubobject (fst _ _ ≫ ListObject.map (fst U (ListObject.obj ρ 𝒩 V)))
        (snd _ _ ≫ fst _ _)
  have hP : ∀ {S : C} (r : S ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V))
      (l : S ⟶ ListObject.obj ρ 𝒩 U) (z : S ⟶ Y ⨿ U) (y : S ⟶ Y),
      P.Factors (lift r (lift l (lift z y))) ↔
        Visits (regroup hD f) r z y ∧ r ≫ ListObject.map (fst _ _) = l := by
    intro S r l z y
    refine (holds_inf ..).trans (and_congr ?_ ?_)
    · rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
    · rw [equalizerSubobject_factors_iff, lift_fst_assoc, lift_snd_assoc, lift_fst]
  have hQ : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (z : S ⟶ Y ⨿ U) (y : S ⟶ Y),
      (existsOn _ P).Factors (lift l (lift z y)) ↔
        ∃ r : S ⟶ ListObject.obj ρ 𝒩 (U ⊗ ListObject.obj ρ 𝒩 V),
          Visits (regroup hD f) r z y ∧ r ≫ ListObject.map (fst _ _) = l := by
    intro S l z y
    rw [factors_existsOn_of_unique]
    · exact exists_congr fun r => hP r l z y
    · intro S x r₁ r₂ h₁ h₂
      obtain ⟨l, x, rfl⟩ := exists_eq_lift x
      obtain ⟨z, y, rfl⟩ := exists_eq_lift x
      exact visits_unique hD f ((hP ..).mp h₁).1 ((hP ..).mp h₂).1
  have hR : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (z : S ⟶ Y ⨿ U) (y : S ⟶ Y),
      (validLocus (continuation (traceMap hD hb hN (regroup hD f)))
        (snd _ _ ≫ fst _ _ ≫ coprod.inl) (fst _ _) (snd _ _ ≫ snd _ _)).Factors
          (lift l (lift z y)) ↔ Rest (traceMap hD hb hN (regroup hD f)) z l y := by
    intro S l z y
    rw [factors_validLocus, Rest]
    components
  refine (hQ l z y).mp (ListObject.induction_imp _ _ ?_ ?_ l _ ((hR l z y).mpr h))
  · intro S γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    rw [hR, rest_nil] at h
    exact (hQ _ _ _).mpr ⟨_, (visits_nil _ _ _).mpr h, ListObject.nil_map _⟩
  · intro S u l ih γ h
    obtain ⟨z, y, rfl⟩ := exists_eq_lift γ
    rw [hR, rest_cons] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨z', hz, h⟩ := (valid_iff_rest _).mp h
    obtain ⟨b, hb'⟩ := (traceMap_iff hD hb hN _ _ _).mp hz
    obtain ⟨r, hr, hl⟩ := (hQ _ _ _).mp (ih (𝟙 S) (lift z' y) (by
      rw [hR, Category.id_comp]
      exact h))
    rw [Category.id_comp] at hl
    exact (hQ _ _ _).mpr ⟨lift (lift u b) r ≫ ListObject.cons,
      (visits_cons _ _ _ _ _ _).mpr ⟨rfl, z', hb', hr⟩,
      by rw [ListObject.cons_map, lift_fst, hl]⟩

/-- **Cutting a history of `f` gives an outer history**, whose states are the visits to `U`. -/
theorem valid_outer {w : T ⟶ X ⨿ U} {t : T ⟶ ListObject.obj ρ 𝒩 (U ⨿ V)} {y : T ⟶ Y}
    (h : Valid f ((w ≫ coprod.inl) ≫ assocHom X U V) t y) :
    Valid (traceMap hD hb hN (regroup hD f)) w
      ((t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) ≫ ListObject.map (fst _ _)) y := by
  obtain ⟨z, hz, hr⟩ := exists_of_cut hD f h
  exact (valid_iff_rest _).mpr ⟨z, (traceMap_iff hD hb hN _ _ _).mpr ⟨_, hz⟩,
    rest_of_visits hD hb hN _ hr⟩

/-- **Replacing every inner call by its finite block** gives a history of `f`. -/
theorem exists_valid_inner {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid (traceMap hD hb hN (regroup hD f)) w l y) :
    ∃ t : T ⟶ ListObject.obj ρ 𝒩 (U ⨿ V),
      Valid f ((w ≫ coprod.inl) ≫ assocHom X U V) t y ∧
        (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) ≫ ListObject.map (fst _ _) = l := by
  obtain ⟨z, hz, h⟩ := (valid_iff_rest _).mp h
  obtain ⟨b, hb'⟩ := (traceMap_iff hD hb hN _ _ _).mp hz
  obtain ⟨r, hr, hl⟩ := exists_visits hD hb hN f h
  refine ⟨_, valid_join hD f hb' hr, ?_⟩
  rw [← Category.assoc, ListObject.join_cut, lift_snd, hl]

/-- **Vanishing at `U + V`**, by comparison of histories. -/
theorem traceMap_sum :
    traceMap hD hb hN f = traceMap hD hb hN (traceMap hD hb hN (regroup hD f)) := by
  refine traceMap_eq_of_histories hD hb hN _ _ (fun T x t y h => ?_) (fun T x l y h => ?_)
  · rw [← assocHom_left x] at h
    exact ⟨_, valid_outer hD hb hN f h⟩
  · obtain ⟨t, ht, -⟩ := exists_valid_inner hD hb hN f h
    rw [assocHom_left] at ht
    exact ⟨t, ht⟩

/-- **The witness isomorphism of vanishing at `U + V`**: it preserves the initial state and the
output, and the states of the outer history are the visits to `U`. -/
theorem exists_vanishingIso : ∃ i : historyObject 𝒩 f ≅
    historyObject 𝒩 (traceMap hD hb hN (regroup hD f)), i.hom ≫ initialState _ = initialState _ ∧
      i.hom ≫ finalOutput _ = finalOutput _ ∧
      (states f ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) ≫ ListObject.map (fst _ _) =
        i.hom ≫ states (traceMap hD hb hN (regroup hD f)) := by
  refine exists_historyIso f (traceMap hD hb hN (regroup hD f))
    (fun _ t l => (t ≫ ListObject.cut ρ 𝒩 U V ≫ snd _ _) ≫ ListObject.map (fst _ _) = l)
    (fun T x t y h => ?_) (fun T x l y h => ?_)
  · rw [← assocHom_left x] at h
    exact ⟨_, valid_outer hD hb hN f h, rfl⟩
  · obtain ⟨t, ht, -⟩ := exists_valid_inner hD hb hN f h
    rw [assocHom_left] at ht
    exact ⟨t, ht⟩

end Outer

end TraceHistory

end EffectiveDomainTheory
