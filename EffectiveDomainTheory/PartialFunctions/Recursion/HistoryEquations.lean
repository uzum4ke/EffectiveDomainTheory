import EffectiveDomainTheory.PartialFunctions.Recursion.TraceHistories

/-!
# The trace equations on complete histories (§34.5, Lemma 34.15)

For every trace equation, except vanishing at a sum, this file compares the complete histories of
the two sides by an explicit operation on the lists of interface states, and concludes equality of
the classified partial maps. Vanishing at a sum is in `HistoryVanishing`.

* **Naturality** for partial maps `a : X' ⇀ X` and `b : Y ⇀ Y'` (`valid_natural`,
  `traceMap_natural`). The witness for `a` is the initial item and the witness for `b` the final
  item; the middle history is unchanged.
* **Dinaturality** for `f : X + U ⇀ Y + V` and a partial `g : V ⇀ U` (`valid_cutAfter_iff`,
  `valid_dinatural`, `traceMap_dinatural`). The two histories have the same calls. The interface
  cut is moved from just after each `g`-call to just before it, that is, the list `l : U*` is the
  result of `g` on the entries of `m : V*` (`traverse`).
* **Vanishing at `0`**: there is only the direct-return history (`valid_empty`, `traceMap_empty`).
* **Superposing**: the unaffected summand never enters the interface, and the other histories are
  unchanged (`valid_superpose_left`, `valid_superpose_right`, `traceMap_superpose`).
* **Yanking**: the symmetry has exactly an entry and an exit with the same value (`valid_swap`,
  `traceMap_swap`).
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
open PartialMapClassifier (bind bind_value unit_bind bind_unit pairWith pairWith_value)

variable [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} {U V : C}

/-- Compute the components of a generalized element of a product context. -/
macro "components" : tactic =>
  `(tactic| simp only [lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc])

/-! ## Rule induction on histories -/

/-- **Rule induction on histories.** The states are the elements of `W`, with `p : W → X + U`, and
the output `y` and all further data are fixed in the context `T`. -/
theorem Valid.induct {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj} (p : W ⟶ X ⨿ U) {y : T ⟶ Y}
    (Q : Subobject (ListObject.obj ρ 𝒩 U ⊗ (W ⊗ T)))
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T) (s : S ⟶ W), Exits f (s ≫ p) (e ≫ y) →
      Q.Factors (lift (toUnit S ≫ ListObject.nil ρ 𝒩 U) (lift s e)))
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (s : S ⟶ W) (u : S ⟶ U) (l : S ⟶ ListObject.obj ρ 𝒩 U),
      Enters f (s ≫ p) u → Valid f (u ≫ coprod.inr) l (e ≫ y) →
      (∀ ⦃S' : C⦄ (e' : S' ⟶ S) (s' : S' ⟶ W), s' ≫ p = (e' ≫ u) ≫ coprod.inr →
        Q.Factors (lift (e' ≫ l) (lift s' (e' ≫ e)))) →
      Q.Factors (lift (lift u l ≫ ListObject.cons) (lift s e)))
    {s : T ⟶ W} {l : T ⟶ ListObject.obj ρ 𝒩 U} (h : Valid f (s ≫ p) l y) :
    Q.Factors (lift l (lift s (𝟙 T))) := by
  have hP : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (s : S ⟶ W) (e : S ⟶ T),
      (validLocus f (snd _ _ ≫ fst W T ≫ p) (fst (ListObject.obj ρ 𝒩 U) _)
        (snd _ _ ≫ snd _ _ ≫ y)).Factors (lift l (lift s e)) ↔ Valid f (s ≫ p) l (e ≫ y) := by
    intro S l s e
    rw [factors_validLocus]
    components
  refine ListObject.induction_imp _ Q ?_ ?_ l _ ((hP l s (𝟙 T)).mpr (by rwa [Category.id_comp]))
  · intro S γ h
    obtain ⟨s, e, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_nil] at h
    exact h0 e s h
  · intro S u l ih γ h
    obtain ⟨s, e, rfl⟩ := exists_eq_lift γ
    rw [hP, valid_cons] at h
    refine hs e s u l h.1 h.2 (fun S' e' s' hs' => ih e' _ ((hP _ _ _).mpr ?_))
    have k := h.2.comp e'
    rw [hs', Category.assoc, Category.assoc]
    exact k

/-- The history of an immediate exit. -/
theorem valid_of_exits {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {w : T ⟶ X ⨿ U} {y : T ⟶ Y}
    (h : Exits f w y) {l : T ⟶ ListObject.obj ρ 𝒩 U} {y' : T ⟶ Y} :
    Valid f w l y' ↔ l = toUnit T ≫ ListObject.nil ρ 𝒩 U ∧ y' = y := by
  constructor
  · exact fun h' => valid_unique h' ((valid_nil f w y).mpr h)
  · rintro ⟨rfl, rfl⟩
    exact (valid_nil f w y').mpr h

/-- The histories depend only on the result of the first transition and on the transitions of the
interface states. -/
theorem valid_congr {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {f' : X' ⨿ U ⟶ (L (Y ⨿ U)).obj}
    (hU : coprod.inr ≫ f = coprod.inr ≫ f') {w : T ⟶ X ⨿ U} {w' : T ⟶ X' ⨿ U}
    (h : w ≫ f = w' ≫ f') {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y} :
    Valid f w l y ↔ Valid f' w' l y := by
  have key : ∀ {X X' : C} {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj} {f' : X' ⨿ U ⟶ (L (Y ⨿ U)).obj}
      (_ : coprod.inr ≫ f = coprod.inr ≫ f') {w : T ⟶ X ⨿ U} {w' : T ⟶ X' ⨿ U}
      (_ : w ≫ f = w' ≫ f'), Valid f w l y → Valid f' w' l y := by
    intro X X' f f' hU w w' h hv
    have hQ : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (s : S ⟶ pullback f f') (e : S ⟶ T),
        (validLocus f' (snd _ _ ≫ fst (pullback f f') T ≫ pullback.snd f f')
          (fst (ListObject.obj ρ 𝒩 U) _) (snd _ _ ≫ snd _ _ ≫ y)).Factors (lift l (lift s e)) ↔
          Valid f' (s ≫ pullback.snd f f') l (e ≫ y) := by
      intro S l s e
      rw [factors_validLocus]
      components
    have k := Valid.induct (f := f) (pullback.fst f f') (y := y)
      (validLocus f' (snd _ _ ≫ fst (pullback f f') T ≫ pullback.snd f f')
        (fst (ListObject.obj ρ 𝒩 U) _) (snd _ _ ≫ snd _ _ ≫ y))
      (fun S e s h => ?_) (fun S e s u l h _ ih => ?_) (s := pullback.lift w w' h) (l := l)
      (by rwa [pullback.lift_fst])
    · have k := (hQ _ _ _).mp k
      rwa [pullback.lift_snd, Category.id_comp] at k
    · rw [hQ, valid_nil, Exits, Category.assoc, ← pullback.condition, ← Category.assoc]
      exact h
    · rw [hQ, valid_cons]
      refine ⟨?_, ?_⟩
      · rw [Enters, Category.assoc, ← pullback.condition, ← Category.assoc]
        exact h
      · have i := (hQ _ _ _).mp (ih (𝟙 S) (pullback.lift (u ≫ coprod.inr) (u ≫ coprod.inr)
          (by rw [Category.assoc, hU, Category.assoc])) (by
            rw [pullback.lift_fst, Category.id_comp]))
        rwa [pullback.lift_snd, Category.id_comp, Category.id_comp] at i
  exact ⟨key hU h, key hU.symm h.symm⟩

/-! ## Sums of partial maps -/

section Sums

variable (hD : IsDominance ρ σ)

/-- An element of a sum which is nowhere in the right summand is in the left one. -/
theorem exists_inl {w : T ⟶ X ⨿ U} (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (u : S ⟶ U),
    e ≫ w = u ≫ coprod.inr → Truth.Degenerate ρ S) : ∃ x : T ⟶ X, w = x ≫ coprod.inl := by
  have := (FiniteSums.coprod_isDisjointUnion ρ X U).mono_left
  obtain ⟨x, hx⟩ := (Subobject.mk_factors_iff (coprod.inl : X ⟶ X ⨿ U) w).mp
    ((FiniteSums.coprod_isDisjointUnion ρ X U).cases w
      (fun S e x hx => by
        rw [hx]
        exact (Subobject.mk_factors_iff (coprod.inl : X ⟶ X ⨿ U) _).mpr ⟨x, rfl⟩)
      (fun S e u hu => (h e u hu).factors _ _))
  exact ⟨x, hx.symm⟩

/-- An element of a sum which is nowhere in the left summand is in the right one. -/
theorem exists_inr {w : T ⟶ X ⨿ U} (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X),
    e ≫ w = x ≫ coprod.inl → Truth.Degenerate ρ S) : ∃ u : T ⟶ U, w = u ≫ coprod.inr := by
  have := (FiniteSums.coprod_isDisjointUnion ρ X U).mono_right
  obtain ⟨u, hu⟩ := (Subobject.mk_factors_iff (coprod.inr : U ⟶ X ⨿ U) w).mp
    ((FiniteSums.coprod_isDisjointUnion ρ X U).cases w
      (fun S e x hx => (h e x hx).factors _ _)
      (fun S e u hu => by
        rw [hu]
        exact (Subobject.mk_factors_iff (coprod.inr : U ⟶ X ⨿ U) _).mpr ⟨u, rfl⟩))
  exact ⟨u, hu.symm⟩

/-- **The sum `a + b` of partial maps.** -/
def kmap (a : X ⟶ (L X').obj) (b : U ⟶ (L V).obj) : X ⨿ U ⟶ (L (X' ⨿ V)).obj :=
  coprod.desc (a ≫ bind hD L (coprod.inl ≫ (L (X' ⨿ V)).defined))
    (b ≫ bind hD L (coprod.inr ≫ (L (X' ⨿ V)).defined))

variable (a : X ⟶ (L X').obj) (b : U ⟶ (L V).obj)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem kmap_inl (x : T ⟶ X) (z : T ⟶ X' ⨿ V) :
    (x ≫ coprod.inl) ≫ kmap hD a b = z ≫ (L (X' ⨿ V)).defined ↔
      ∃ x' : T ⟶ X', x ≫ a = x' ≫ (L X').defined ∧ z = x' ≫ coprod.inl := by
  rw [kmap, Category.assoc, coprod.inl_desc, ← Category.assoc, bind_value]
  refine exists_congr fun x' => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ((cancel_mono (L (X' ⨿ V)).defined).mp ((Category.assoc ..).trans h)).symm
  · rw [h, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem kmap_inr (u : T ⟶ U) (z : T ⟶ X' ⨿ V) :
    (u ≫ coprod.inr) ≫ kmap hD a b = z ≫ (L (X' ⨿ V)).defined ↔
      ∃ v : T ⟶ V, u ≫ b = v ≫ (L V).defined ∧ z = v ≫ coprod.inr := by
  rw [kmap, Category.assoc, coprod.inr_desc, ← Category.assoc, bind_value]
  refine exists_congr fun x' => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ((cancel_mono (L (X' ⨿ V)).defined).mp ((Category.assoc ..).trans h)).symm
  · rw [h, Category.assoc]

/-- The value of `a + b` is in the left summand exactly when the argument is. -/
theorem kmap_eq_inl (w : T ⟶ X ⨿ U) (x' : T ⟶ X') :
    w ≫ kmap hD a b = (x' ≫ coprod.inl) ≫ (L (X' ⨿ V)).defined ↔
      ∃ x : T ⟶ X, w = x ≫ coprod.inl ∧ x ≫ a = x' ≫ (L X').defined := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := exists_inl (ρ := ρ) (w := w) (fun S e u hu => by
      obtain ⟨v, -, hv⟩ := (kmap_inr hD a b u (e ≫ x' ≫ coprod.inl)).mp (by
        rw [← hu, Category.assoc, h, Category.assoc, Category.assoc, Category.assoc])
      exact (FiniteSums.coprod_isDisjointUnion ρ X' V).disjoint (e ≫ x') v
        ((Category.assoc ..).trans hv))
    obtain ⟨x'', h₁, h₂⟩ := (kmap_inl hD a b x _).mp h
    have := (FiniteSums.coprod_isDisjointUnion ρ X' V).mono_left
    exact ⟨x, rfl, by rw [h₁, (cancel_mono _).mp h₂]⟩
  · rintro ⟨x, rfl, h⟩
    exact (kmap_inl hD a b x _).mpr ⟨x', h, rfl⟩

/-- The value of `a + b` is in the right summand exactly when the argument is. -/
theorem kmap_eq_inr (w : T ⟶ X ⨿ U) (v : T ⟶ V) :
    w ≫ kmap hD a b = (v ≫ coprod.inr) ≫ (L (X' ⨿ V)).defined ↔
      ∃ u : T ⟶ U, w = u ≫ coprod.inr ∧ u ≫ b = v ≫ (L V).defined := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := exists_inr (ρ := ρ) (w := w) (fun S e x hx => by
      obtain ⟨x', -, hx'⟩ := (kmap_inl hD a b x (e ≫ v ≫ coprod.inr)).mp (by
        rw [← hx, Category.assoc, h, Category.assoc, Category.assoc, Category.assoc])
      exact (FiniteSums.coprod_isDisjointUnion ρ X' V).disjoint x' (e ≫ v)
        (hx'.symm.trans (Category.assoc ..).symm))
    obtain ⟨v', h₁, h₂⟩ := (kmap_inr hD a b u _).mp h
    have := (FiniteSums.coprod_isDisjointUnion ρ X' V).mono_right
    exact ⟨u, rfl, by rw [h₁, (cancel_mono _).mp h₂]⟩
  · rintro ⟨u, rfl, h⟩
    exact (kmap_inr hD a b u _).mpr ⟨v, h, rfl⟩

end Sums

/-! ## Naturality -/

section Naturality

variable (hD : IsDominance ρ σ)

/-- `(b + 1) f`. -/
def after (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj) : X ⨿ U ⟶ (L (Y' ⨿ U)).obj :=
  f ≫ bind hD L (kmap hD b (L U).defined)

/-- `f (a + 1)`. -/
def before (a : X' ⟶ (L X).obj) (f : X ⨿ U ⟶ (L Y).obj) : X' ⨿ U ⟶ (L Y).obj :=
  kmap hD a (L U).defined ≫ bind hD L f

theorem exits_after (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj) (w : T ⟶ X ⨿ U)
    (y' : T ⟶ Y') : Exits (after hD f b) w y' ↔
      ∃ y : T ⟶ Y, Exits f w y ∧ y ≫ b = y' ≫ (L Y').defined := by
  rw [Exits, after, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨y, rfl, hy⟩ := (kmap_eq_inl hD _ _ _ _).mp h
    exact ⟨y, hz, hy⟩
  · rintro ⟨y, hz, hy⟩
    exact ⟨_, hz, (kmap_eq_inl hD _ _ _ _).mpr ⟨y, rfl, hy⟩⟩

theorem enters_after (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj) (w : T ⟶ X ⨿ U)
    (u : T ⟶ U) : Enters (after hD f b) w u ↔ Enters f w u := by
  rw [Enters, after, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨u', rfl, hu⟩ := (kmap_eq_inr hD _ _ _ _).mp h
    rwa [(cancel_mono _).mp hu] at hz
  · exact fun hz => ⟨_, hz, (kmap_eq_inr hD _ _ _ _).mpr ⟨u, rfl, rfl⟩⟩

/-- **The histories of `(b + 1) f`** are those of `f`, with a witness for `b` as the final item. -/
theorem valid_after (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj) {w : T ⟶ X ⨿ U}
    {l : T ⟶ ListObject.obj ρ 𝒩 U} {y' : T ⟶ Y'} : Valid (after hD f b) w l y' ↔
      ∃ y : T ⟶ Y, Valid f w l y ∧ y ≫ b = y' ≫ (L Y').defined := by
  constructor
  · intro h
    let P : Subobject (Y ⊗ (ListObject.obj ρ 𝒩 U ⊗ ((X ⨿ U) ⊗ T))) :=
      validLocus f (snd _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) (fst _ _) ⊓
        equalizerSubobject (fst _ _ ≫ b) ((snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ y') ≫ (L Y').defined)
    have hP : ∀ {S : C} (y : S ⟶ Y) (l : S ⟶ ListObject.obj ρ 𝒩 U) (w : S ⟶ X ⨿ U)
        (e : S ⟶ T), P.Factors (lift y (lift l (lift w e))) ↔
          Valid f w l y ∧ y ≫ b = (e ≫ y') ≫ (L Y').defined := by
      intro S y l w e
      refine (holds_inf ..).trans (and_congr ?_ ?_)
      · rw [factors_validLocus]
        components
      · rw [equalizerSubobject_factors_iff]
        components
    have hQ : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (w : S ⟶ X ⨿ U) (e : S ⟶ T),
        (existsOn Y P).Factors (lift l (lift w e)) ↔
          ∃ y : S ⟶ Y, Valid f w l y ∧ y ≫ b = (e ≫ y') ≫ (L Y').defined := by
      intro S l w e
      rw [factors_existsOn_of_unique]
      · exact exists_congr fun y => hP y l w e
      · intro S x y₁ y₂ h₁ h₂
        obtain ⟨l, x, rfl⟩ := exists_eq_lift x
        obtain ⟨w, e, rfl⟩ := exists_eq_lift x
        exact (valid_unique ((hP ..).mp h₁).1 ((hP ..).mp h₂).1).2
    have k := (hQ _ _ _).mp (Valid.induct (𝟙 _) (existsOn Y P) (fun S e w h => ?_)
      (fun S e w u l h _ ih => ?_) (s := w) (l := l) (by rwa [Category.comp_id]))
    · simpa only [Category.id_comp] using k
    · rw [Category.comp_id] at h
      obtain ⟨y, hy, hb⟩ := (exits_after hD f b _ _).mp h
      exact (hQ _ _ _).mpr ⟨y, (valid_nil f w y).mpr hy, hb⟩
    · rw [Category.comp_id, enters_after] at h
      obtain ⟨y, hy, hb⟩ := (hQ _ _ _).mp (ih (𝟙 S) (u ≫ coprod.inr) (by
        rw [Category.comp_id, Category.id_comp]))
      rw [Category.id_comp] at hy hb
      exact (hQ _ _ _).mpr ⟨y, (valid_cons f w u l y).mpr ⟨h, hy⟩, hb⟩
  · rintro ⟨y, h, hb⟩
    have hQ : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (w : S ⟶ X ⨿ U) (e : S ⟶ T),
        (validLocus (after hD f b) (snd _ _ ≫ fst (X ⨿ U) T) (fst (ListObject.obj ρ 𝒩 U) _)
          (snd _ _ ≫ snd _ _ ≫ y')).Factors (lift l (lift w e)) ↔
          Valid (after hD f b) w l (e ≫ y') := by
      intro S l w e
      rw [factors_validLocus]
      components
    have k := (hQ _ _ _).mp (Valid.induct (f := f) (𝟙 _) (y := y)
      (validLocus (after hD f b) (snd _ _ ≫ fst (X ⨿ U) T) (fst (ListObject.obj ρ 𝒩 U) _)
        (snd _ _ ≫ snd _ _ ≫ y')) (fun S e w h => ?_)
      (fun S e w u l h _ ih => ?_) (s := w) (l := l) (by rwa [Category.comp_id]))
    · simpa only [Category.id_comp] using k
    · rw [Category.comp_id] at h
      rw [hQ, valid_nil, exits_after]
      exact ⟨_, h, by rw [Category.assoc, hb, Category.assoc]⟩
    · rw [Category.comp_id] at h
      have i := (hQ _ _ _).mp (ih (𝟙 S) (u ≫ coprod.inr) (by
        rw [Category.comp_id, Category.id_comp]))
      rw [Category.id_comp] at i
      rw [Category.id_comp] at i
      rw [hQ, valid_cons, enters_after]
      exact ⟨h, i⟩

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inr_before (a : X' ⟶ (L X).obj) (f : X ⨿ U ⟶ (L Y).obj) :
    coprod.inr ≫ before hD a f = coprod.inr ≫ f := by
  rw [before, ← Category.assoc, kmap, coprod.inr_desc, unit_bind, Category.assoc, unit_bind]

/-- **The histories of `f (a + 1)`** are those of `f`, with a witness for `a` as the initial
item. -/
theorem valid_before (a : X' ⟶ (L X).obj) (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) {x' : T ⟶ X'}
    {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y} :
    Valid (before hD a f) (x' ≫ coprod.inl) l y ↔
      ∃ x : T ⟶ X, x' ≫ a = x ≫ (L X).defined ∧ Valid f (x ≫ coprod.inl) l y := by
  have key : ∀ x : T ⟶ X, x' ≫ a = x ≫ (L X).defined →
      (Valid (before hD a f) (x' ≫ coprod.inl) l y ↔ Valid f (x ≫ coprod.inl) l y) := by
    intro x hx
    refine valid_congr (inr_before hD a f) ?_
    rw [before, ← Category.assoc, (kmap_inl hD a _ x' _).mpr ⟨x, hx, rfl⟩, Category.assoc,
      unit_bind]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h.defined
    rw [before, ← Category.assoc, bind_value] at hz
    obtain ⟨w, hw, -⟩ := hz
    obtain ⟨x, hx, -⟩ := (kmap_inl hD a _ x' _).mp hw
    exact ⟨x, hx, (key x hx).mp h⟩
  · rintro ⟨x, hx, h⟩
    exact (key x hx).mpr h

/-- **Naturality on histories**: the middle history is unchanged. -/
theorem valid_natural (a : X' ⟶ (L X).obj) (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj)
    {x' : T ⟶ X'} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y' : T ⟶ Y'} :
    Valid (after hD (before hD a f) b) (x' ≫ coprod.inl) l y' ↔
      ∃ (x : T ⟶ X) (y : T ⟶ Y), x' ≫ a = x ≫ (L X).defined ∧
        Valid f (x ≫ coprod.inl) l y ∧ y ≫ b = y' ≫ (L Y').defined := by
  rw [valid_after]
  constructor
  · rintro ⟨y, h, hb⟩
    obtain ⟨x, hx, h⟩ := (valid_before hD a f).mp h
    exact ⟨x, y, hx, h, hb⟩
  · rintro ⟨x, y, hx, h, hb⟩
    exact ⟨y, (valid_before hD a f).mpr ⟨x, hx, h⟩, hb⟩

/-- **Naturality of the trace for partial maps**, by comparison of histories. -/
theorem traceMap_natural (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (a : X' ⟶ (L X).obj) (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) (b : Y ⟶ (L Y').obj) :
    traceMap hD hb hN (after hD (before hD a f) b) =
      (a ≫ bind hD L (traceMap hD hb hN f)) ≫ bind hD L b := by
  refine PartialMapClassifier.hom_ext _ fun x' y' => ?_
  rw [traceMap_iff, ← Category.assoc, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨x, y, hx, h, hy⟩ := (valid_natural hD a f b).mp h
    exact ⟨y, (bind_value hD L _ _ _).mpr
      ⟨x, hx, (traceMap_iff hD hb hN f x y).mpr ⟨l, h⟩⟩, hy⟩
  · rintro ⟨y, h, hy⟩
    obtain ⟨x, hx, h⟩ := (bind_value hD L _ _ _).mp h
    obtain ⟨l, h⟩ := (traceMap_iff hD hb hN f x y).mp h
    exact ⟨l, (valid_natural hD a f b).mpr ⟨x, y, hx, h, hy⟩⟩

end Naturality

/-! ## Dinaturality -/

section Traverse

variable (hD : IsDominance ρ σ) (g : V ⟶ (L U).obj)

variable (𝒩) in
/-- One step of `traverse`: `(v, t) ↦ g(v) :: t`, when `g(v)` and `t` are defined. -/
def traverseStep : V ⊗ (L (ListObject.obj ρ 𝒩 U)).obj ⟶ (L (ListObject.obj ρ 𝒩 U)).obj :=
  pairWith L (snd _ _) (fst _ _ ≫ g) ≫ bind hD L
    (pairWith L (snd _ _) (fst _ _) ≫ bind hD L (ListObject.cons ≫ (L _).defined))

theorem traverseStep_value (v : T ⟶ V) (t : T ⟶ (L (ListObject.obj ρ 𝒩 U)).obj)
    (l : T ⟶ ListObject.obj ρ 𝒩 U) : lift v t ≫ traverseStep 𝒩 hD g = l ≫ (L _).defined ↔
      ∃ (u : T ⟶ U) (l' : T ⟶ ListObject.obj ρ 𝒩 U), v ≫ g = u ≫ (L U).defined ∧
        t = l' ≫ (L _).defined ∧ l = lift u l' ≫ ListObject.cons := by
  have e₁ : lift v t ≫ pairWith L (snd V (L (ListObject.obj ρ 𝒩 U)).obj) (fst _ _ ≫ g) =
      pairWith L t (v ≫ g) := by
    rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]
  have e₂ : ∀ u : T ⟶ U, lift t u ≫
      pairWith L (snd (L (ListObject.obj ρ 𝒩 U)).obj U) (fst _ _) = pairWith L u t := fun u => by
    rw [pairWith, pairWith, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  rw [traverseStep, ← Category.assoc, e₁, pairWith_bind_value]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [← Category.assoc, e₂, pairWith_bind_value] at h
    obtain ⟨l', hl', h⟩ := h
    exact ⟨u, l', hu, hl', ((cancel_mono _).mp ((Category.assoc ..).trans h)).symm⟩
  · rintro ⟨u, l', hu, hl', rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← Category.assoc, e₂, pairWith_bind_value]
    exact ⟨l', hl', (Category.assoc ..).symm⟩

variable (𝒩) in
/-- **The result of a partial map `g : V ⇀ U` on the entries of a list**, defined when all
entries are in the domain of `g`. -/
def traverse : ListObject.obj ρ 𝒩 V ⟶ (L (ListObject.obj ρ 𝒩 U)).obj :=
  ListObject.rec (ListObject.nil ρ 𝒩 U ≫ (L _).defined) (traverseStep 𝒩 hD g)

theorem traverse_nil : (toUnit T ≫ ListObject.nil ρ 𝒩 V) ≫ traverse 𝒩 hD g =
    (toUnit T ≫ ListObject.nil ρ 𝒩 U) ≫ (L _).defined := by
  rw [Category.assoc, traverse, ListObject.rec_nil, Category.assoc]

theorem traverse_cons (v : T ⟶ V) (m : T ⟶ ListObject.obj ρ 𝒩 V)
    (l : T ⟶ ListObject.obj ρ 𝒩 U) :
    (lift v m ≫ ListObject.cons) ≫ traverse 𝒩 hD g = l ≫ (L _).defined ↔
      ∃ (u : T ⟶ U) (l' : T ⟶ ListObject.obj ρ 𝒩 U), v ≫ g = u ≫ (L U).defined ∧
        m ≫ traverse 𝒩 hD g = l' ≫ (L _).defined ∧ l = lift u l' ≫ ListObject.cons := by
  rw [traverse, ListObject.rec_cons, traverseStep_value]

attribute [irreducible] traverse

end Traverse

section Dinaturality

variable (hD : IsDominance ρ σ) (f : X ⨿ U ⟶ (L (Y ⨿ V)).obj) (g : V ⟶ (L U).obj)

/-- `(1 + g) f`: the interface cut is just after each `g`-call. -/
def cutAfter : X ⨿ U ⟶ (L (Y ⨿ U)).obj := f ≫ bind hD L (kmap hD (L Y).defined g)

/-- `f (1 + g)`: the interface cut is just before each `g`-call. -/
def cutBefore : X ⨿ V ⟶ (L (Y ⨿ V)).obj := kmap hD (L X).defined g ≫ bind hD L f

theorem exits_cutAfter (w : T ⟶ X ⨿ U) (y : T ⟶ Y) : Exits (cutAfter hD f g) w y ↔
    w ≫ f = (y ≫ coprod.inl) ≫ (L (Y ⨿ V)).defined := by
  rw [Exits, cutAfter, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨y', rfl, hy⟩ := (kmap_eq_inl hD _ _ _ _).mp h
    rwa [(cancel_mono _).mp hy] at hz
  · exact fun hz => ⟨_, hz, (kmap_eq_inl hD _ _ _ _).mpr ⟨y, rfl, rfl⟩⟩

theorem enters_cutAfter (w : T ⟶ X ⨿ U) (u : T ⟶ U) : Enters (cutAfter hD f g) w u ↔
    ∃ v : T ⟶ V, w ≫ f = (v ≫ coprod.inr) ≫ (L (Y ⨿ V)).defined ∧
      v ≫ g = u ≫ (L U).defined := by
  rw [Enters, cutAfter, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨v, rfl, hv⟩ := (kmap_eq_inr hD _ _ _ _).mp h
    exact ⟨v, hz, hv⟩
  · rintro ⟨v, hz, hv⟩
    exact ⟨_, hz, (kmap_eq_inr hD _ _ _ _).mpr ⟨v, rfl, hv⟩⟩

/-- The state in `X + U` reached from a state in `(X + U) + V`, by a `g`-call from `V`. -/
def call : (X ⨿ U) ⨿ V ⟶ (L (X ⨿ U)).obj :=
  coprod.desc (L (X ⨿ U)).defined (g ≫ bind hD L (coprod.inr ≫ (L (X ⨿ U)).defined))

/-- The histories with the cut before the `g`-calls, which may start at any state in `X + U`. -/
def cutFrom : (X ⨿ U) ⨿ V ⟶ (L (Y ⨿ V)).obj := call hD g ≫ bind hD L f

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inl_cutFrom (w : T ⟶ X ⨿ U) : (w ≫ coprod.inl) ≫ cutFrom hD f g = w ≫ f := by
  rw [cutFrom, call, Category.assoc, ← Category.assoc coprod.inl, coprod.inl_desc, unit_bind]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inr_call (v : T ⟶ V) (w : T ⟶ X ⨿ U) :
    (v ≫ coprod.inr) ≫ call (X := X) hD g = w ≫ (L (X ⨿ U)).defined ↔
      ∃ u : T ⟶ U, v ≫ g = u ≫ (L U).defined ∧ w = u ≫ coprod.inr := by
  rw [call, Category.assoc, coprod.inr_desc, ← Category.assoc, bind_value]
  refine exists_congr fun u => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ((cancel_mono (L (X ⨿ U)).defined).mp ((Category.assoc ..).trans h)).symm
  · rw [h, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem inr_cutFrom {v : T ⟶ V} {u : T ⟶ U} (h : v ≫ g = u ≫ (L U).defined) :
    (v ≫ coprod.inr) ≫ cutFrom hD f g = (u ≫ coprod.inr) ≫ f := by
  rw [cutFrom, ← Category.assoc, (inr_call hD g v _).mpr ⟨u, h, rfl⟩, Category.assoc, unit_bind]

/-- **Moving the interface cut**: a history with the cut after the `g`-calls comes from a history
with the cut before them. -/
theorem exists_cutFrom {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y}
    (h : Valid (cutAfter hD f g) w l y) : ∃ m : T ⟶ ListObject.obj ρ 𝒩 V,
      Valid (cutFrom hD f g) (w ≫ coprod.inl) m y ∧
        m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
  let P : Subobject (ListObject.obj ρ 𝒩 V ⊗ (ListObject.obj ρ 𝒩 U ⊗ ((X ⨿ U) ⊗ T))) :=
    validLocus (cutFrom hD f g) (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ coprod.inl) (fst _ _)
        (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ y) ⊓
      equalizerSubobject (fst _ _ ≫ traverse 𝒩 hD g) ((snd _ _ ≫ fst _ _) ≫ (L _).defined)
  have hP : ∀ {S : C} (m : S ⟶ ListObject.obj ρ 𝒩 V) (l : S ⟶ ListObject.obj ρ 𝒩 U)
      (w : S ⟶ X ⨿ U) (e : S ⟶ T), P.Factors (lift m (lift l (lift w e))) ↔
        Valid (cutFrom hD f g) (w ≫ coprod.inl) m (e ≫ y) ∧
          m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
    intro S m l w e
    refine (holds_inf ..).trans (and_congr ?_ ?_)
    · rw [factors_validLocus]
      components
    · rw [equalizerSubobject_factors_iff]
      components
  have hQ : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (w : S ⟶ X ⨿ U) (e : S ⟶ T),
      (existsOn _ P).Factors (lift l (lift w e)) ↔ ∃ m : S ⟶ ListObject.obj ρ 𝒩 V,
        Valid (cutFrom hD f g) (w ≫ coprod.inl) m (e ≫ y) ∧
          m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
    intro S l w e
    rw [factors_existsOn_of_unique]
    · exact exists_congr fun m => hP m l w e
    · intro S x m₁ m₂ h₁ h₂
      obtain ⟨l, x, rfl⟩ := exists_eq_lift x
      obtain ⟨w, e, rfl⟩ := exists_eq_lift x
      exact (valid_unique ((hP ..).mp h₁).1 ((hP ..).mp h₂).1).1
  have k := (hQ _ _ _).mp (Valid.induct (𝟙 _) (existsOn _ P) (fun S e w h => ?_)
    (fun S e w u l h _ ih => ?_) (s := w) (l := l) (by rwa [Category.comp_id]))
  · simpa only [Category.id_comp] using k
  · rw [Category.comp_id, exits_cutAfter] at h
    refine (hQ _ _ _).mpr ⟨toUnit S ≫ ListObject.nil ρ 𝒩 V, (valid_nil _ _ _).mpr ?_,
      traverse_nil hD g⟩
    rw [Exits, inl_cutFrom]
    exact h
  · rw [Category.comp_id, enters_cutAfter] at h
    obtain ⟨v, hv, hg⟩ := h
    obtain ⟨m, hm, ht⟩ := (hQ _ _ _).mp (ih (𝟙 S) (u ≫ coprod.inr) (by
      rw [Category.comp_id, Category.id_comp]))
    rw [Category.id_comp] at hm ht
    refine (hQ _ _ _).mpr ⟨lift v m ≫ ListObject.cons, (valid_cons _ _ v m _).mpr ⟨?_, ?_⟩,
      (traverse_cons hD g v m _).mpr ⟨u, l, hg, ht, rfl⟩⟩
    · rw [Enters, inl_cutFrom]
      exact hv
    · refine (valid_congr rfl ?_).mp hm
      rw [inl_cutFrom, inr_cutFrom hD f g hg]

/-- **Moving the interface cut back.** -/
theorem exists_cutAfter {w : T ⟶ (X ⨿ U) ⨿ V} {m : T ⟶ ListObject.obj ρ 𝒩 V} {y : T ⟶ Y}
    (h : Valid (cutFrom hD f g) w m y) :
    ∃ (l : T ⟶ ListObject.obj ρ 𝒩 U) (w' : T ⟶ X ⨿ U),
      w ≫ call hD g = w' ≫ (L (X ⨿ U)).defined ∧ Valid (cutAfter hD f g) w' l y ∧
        m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
  let P : Subobject ((ListObject.obj ρ 𝒩 U ⊗ (X ⨿ U)) ⊗
      (ListObject.obj ρ 𝒩 V ⊗ (((X ⨿ U) ⨿ V) ⊗ T))) :=
    equalizerSubobject (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ call hD g)
        ((fst _ _ ≫ snd _ _) ≫ (L (X ⨿ U)).defined) ⊓
      (validLocus (cutAfter hD f g) (fst _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _)
        (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ y) ⊓
      equalizerSubobject (snd _ _ ≫ fst _ _ ≫ traverse 𝒩 hD g)
        ((fst _ _ ≫ fst _ _) ≫ (L _).defined))
  have hP : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (w' : S ⟶ X ⨿ U)
      (m : S ⟶ ListObject.obj ρ 𝒩 V) (w : S ⟶ (X ⨿ U) ⨿ V) (e : S ⟶ T),
      P.Factors (lift (lift l w') (lift m (lift w e))) ↔
        w ≫ call hD g = w' ≫ (L (X ⨿ U)).defined ∧ Valid (cutAfter hD f g) w' l (e ≫ y) ∧
          m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
    intro S l w' m w e
    refine (holds_inf ..).trans (and_congr ?_ ((holds_inf ..).trans (and_congr ?_ ?_)))
    · rw [equalizerSubobject_factors_iff]
      components
    · rw [factors_validLocus]
      components
    · rw [equalizerSubobject_factors_iff]
      components
  have hQ : ∀ {S : C} (m : S ⟶ ListObject.obj ρ 𝒩 V) (w : S ⟶ (X ⨿ U) ⨿ V) (e : S ⟶ T),
      (existsOn _ P).Factors (lift m (lift w e)) ↔
        ∃ (l : S ⟶ ListObject.obj ρ 𝒩 U) (w' : S ⟶ X ⨿ U),
          w ≫ call hD g = w' ≫ (L (X ⨿ U)).defined ∧ Valid (cutAfter hD f g) w' l (e ≫ y) ∧
            m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
    intro S m w e
    rw [factors_existsOn_of_unique]
    · constructor
      · rintro ⟨z, hz⟩
        obtain ⟨l, w', rfl⟩ := exists_eq_lift z
        exact ⟨l, w', (hP ..).mp hz⟩
      · rintro ⟨l, w', hz⟩
        exact ⟨_, (hP l w' m w e).mpr hz⟩
    · intro S x z₁ z₂ h₁ h₂
      obtain ⟨m, x, rfl⟩ := exists_eq_lift x
      obtain ⟨w, e, rfl⟩ := exists_eq_lift x
      obtain ⟨l₁, w₁, rfl⟩ := exists_eq_lift z₁
      obtain ⟨l₂, w₂, rfl⟩ := exists_eq_lift z₂
      obtain ⟨a₁, -, b₁⟩ := (hP ..).mp h₁
      obtain ⟨a₂, -, b₂⟩ := (hP ..).mp h₂
      rw [(cancel_mono _).mp (a₁.symm.trans a₂), (cancel_mono _).mp (b₁.symm.trans b₂)]
  have k := (hQ _ _ _).mp (Valid.induct (𝟙 _) (existsOn _ P) (fun S e w h => ?_)
    (fun S e w v m h _ ih => ?_) (s := w) (l := m) (by rwa [Category.comp_id]))
  · simpa only [Category.id_comp] using k
  · rw [Category.comp_id, Exits, cutFrom, ← Category.assoc, bind_value] at h
    obtain ⟨w', hw, h⟩ := h
    exact (hQ _ _ _).mpr ⟨_, w', hw, (valid_nil _ _ _).mpr ((exits_cutAfter hD f g _ _).mpr h),
      traverse_nil hD g⟩
  · rw [Category.comp_id, Enters, cutFrom, ← Category.assoc, bind_value] at h
    obtain ⟨w', hw, h⟩ := h
    obtain ⟨l, w'', hw', hl, ht⟩ := (hQ _ _ _).mp (ih (𝟙 S) (v ≫ coprod.inr) (by
      rw [Category.comp_id, Category.id_comp]))
    rw [Category.id_comp] at hl ht
    obtain ⟨u, hu, rfl⟩ := (inr_call hD g v _).mp hw'
    exact (hQ _ _ _).mpr ⟨lift u l ≫ ListObject.cons, w', hw, (valid_cons _ _ u l _).mpr
      ⟨(enters_cutAfter hD f g _ _).mpr ⟨v, h, hu⟩, hl⟩,
      (traverse_cons hD g v m _).mpr ⟨u, l, hu, ht, rfl⟩⟩

/-- From a state in `X + U` the histories with the two cuts correspond. -/
theorem valid_cutAfter_iff {w : T ⟶ X ⨿ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y} :
    Valid (cutAfter hD f g) w l y ↔ ∃ m : T ⟶ ListObject.obj ρ 𝒩 V,
      Valid (cutFrom hD f g) (w ≫ coprod.inl) m y ∧
        m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
  refine ⟨exists_cutFrom hD f g, fun ⟨m, hm, ht⟩ => ?_⟩
  obtain ⟨l', w', hw, hl, ht'⟩ := exists_cutAfter hD f g hm
  rw [call, Category.assoc, coprod.inl_desc] at hw
  rw [(cancel_mono _).mp hw, (cancel_mono _).mp (ht.symm.trans ht')]
  exact hl

/-- Starting in `X`, the histories with the cut before the `g`-calls are those of `f (1 + g)`. -/
theorem valid_cutBefore_iff {x : T ⟶ X} {m : T ⟶ ListObject.obj ρ 𝒩 V} {y : T ⟶ Y} :
    Valid (cutFrom hD f g) ((x ≫ coprod.inl) ≫ coprod.inl) m y ↔
      Valid (cutBefore hD f g) (x ≫ coprod.inl) m y := by
  refine valid_congr ?_ ?_
  · rw [cutFrom, cutBefore, call, kmap, ← Category.assoc, ← Category.assoc, coprod.inr_desc,
      coprod.inr_desc]
  · rw [inl_cutFrom, cutBefore, ← Category.assoc,
      (kmap_inl hD (L X).defined g x _).mpr ⟨x, rfl, rfl⟩, Category.assoc (x ≫ _), unit_bind]

/-- **Dinaturality on histories.** The histories of `(1 + g) f` over `U` and of `f (1 + g)` over
`V` with the same initial state and output correspond, and the list over `U` is the result of `g`
on the list over `V`. -/
theorem valid_dinatural {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Y} :
    Valid (cutAfter hD f g) (x ≫ coprod.inl) l y ↔ ∃ m : T ⟶ ListObject.obj ρ 𝒩 V,
      Valid (cutBefore hD f g) (x ≫ coprod.inl) m y ∧
        m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
  rw [valid_cutAfter_iff]
  exact exists_congr fun m => and_congr_left fun _ => valid_cutBefore_iff hD f g

/-- Every entry of a history of `f (1 + g)` is in the domain of `g`. -/
theorem valid_dinatural' {x : T ⟶ X} {m : T ⟶ ListObject.obj ρ 𝒩 V} {y : T ⟶ Y}
    (h : Valid (cutBefore hD f g) (x ≫ coprod.inl) m y) :
    ∃ l : T ⟶ ListObject.obj ρ 𝒩 U, Valid (cutAfter hD f g) (x ≫ coprod.inl) l y ∧
      m ≫ traverse 𝒩 hD g = l ≫ (L _).defined := by
  obtain ⟨l, w', hw, hl, ht⟩ := exists_cutAfter hD f g ((valid_cutBefore_iff hD f g).mpr h)
  rw [call, Category.assoc, coprod.inl_desc] at hw
  rw [← (cancel_mono _).mp hw] at hl
  exact ⟨l, hl, ht⟩

/-- **Dinaturality of the trace for a partial `g`**, including its domain, by comparison of
histories. -/
theorem traceMap_dinatural (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    traceMap hD hb hN (cutAfter hD f g) = traceMap hD hb hN (cutBefore hD f g) :=
  traceMap_eq_of_histories hD hb hN _ _
    (fun _ _ _ _ h => let ⟨m, hm, _⟩ := (valid_dinatural hD f g).mp h; ⟨m, hm⟩)
    (fun _ _ _ _ h => let ⟨l, hl, _⟩ := valid_dinatural' hD f g h; ⟨l, hl⟩)

variable (𝒩) in
/-- **The witness isomorphism of dinaturality**: it preserves the initial state and the output, and
`g` carries the states before its calls to the states after them. -/
theorem exists_dinaturalIso : ∃ i : historyObject 𝒩 (cutBefore hD f g) ≅
    historyObject 𝒩 (cutAfter hD f g), i.hom ≫ initialState _ = initialState _ ∧
      i.hom ≫ finalOutput _ = finalOutput _ ∧
      states (cutBefore hD f g) ≫ traverse 𝒩 hD g =
        (i.hom ≫ states (cutAfter hD f g)) ≫ (L _).defined :=
  exists_historyIso (cutBefore hD f g) (cutAfter hD f g)
    (fun _ m l => m ≫ traverse 𝒩 hD g = l ≫ (L _).defined)
    (fun _ _ _ _ h => valid_dinatural' hD f g h)
    (fun _ _ _ _ h => let ⟨m, hm, _⟩ := (valid_dinatural hD f g).mp h; ⟨m, hm⟩)

end Dinaturality

/-! ## Vanishing at the empty interface -/

section Empty

variable (f : X ⨿ (⊥_ C) ⟶ (L (Y ⨿ (⊥_ C))).obj)

omit [MonoidalClosed C] [HasFiniteCoproducts C] in
theorem degenerate_of_initial [MonoidalClosed C] [HasInitial C] (u : T ⟶ ⊥_ C) :
    Truth.Degenerate ρ T :=
  (FiniteSums.degenerate_of_isInitial initialIsInitial).comp u

/-- **At the empty interface there is only the direct-return history.** -/
theorem valid_empty {w : T ⟶ X ⨿ (⊥_ C)} {l : T ⟶ ListObject.obj ρ 𝒩 (⊥_ C)} {y : T ⟶ Y} :
    Valid f w l y ↔ l = toUnit T ≫ ListObject.nil ρ 𝒩 (⊥_ C) ∧ Exits f w y := by
  constructor
  · intro h
    have k : (equalizerSubobject (w ≫ f) ((y ≫ coprod.inl) ≫ (L (Y ⨿ (⊥_ C))).defined)).Factors
        (𝟙 T) := by
      refine ListObject.cases_on l (fun S e he => ?_) (fun S e u l' _ => ?_)
      · have k := h.comp e
        rw [he, valid_nil] at k
        rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, k]
        simp only [Category.assoc]
      · exact (degenerate_of_initial (ρ := ρ) u).factors _ _
    rw [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k
    exact ⟨((valid_of_exits k).mp h).1, k⟩
  · rintro ⟨rfl, h⟩
    exact (valid_nil f w y).mpr h

/-- **Vanishing at `0`**: the trace of `f : X + 0 ⇀ Y + 0` is `f`, along `X + 0 = X`. -/
theorem traceMap_empty (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : traceMap hD hb hN f = (coprod.inl ≫ f) ≫
      bind hD L (coprod.desc (L Y).defined (initial.to _)) := by
  refine PartialMapClassifier.hom_ext _ fun x y => ?_
  rw [traceMap_iff, ← Category.assoc, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨_, ((valid_empty f).mp h).2, by rw [Category.assoc, coprod.inl_desc]⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨y', rfl⟩ := exists_inl (ρ := ρ) (w := z) (fun S _ u _ => degenerate_of_initial u)
    rw [Category.assoc, coprod.inl_desc] at h
    rw [(cancel_mono _).mp h] at hz
    exact ⟨_, (valid_empty f).mpr ⟨rfl, hz⟩⟩

end Empty

/-! ## Superposing -/

section Superposing

variable (hD : IsDominance ρ σ) (Z) (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

/-- `1_Z + f : (Z + X) + U ⇀ (Z + Y) + U`. -/
def superpose : (Z ⨿ X) ⨿ U ⟶ (L ((Z ⨿ Y) ⨿ U)).obj :=
  coprod.desc (coprod.desc ((coprod.inl ≫ coprod.inl) ≫ (L _).defined)
      (coprod.inl ≫ after hD f (coprod.inr ≫ (L (Z ⨿ Y)).defined)))
    (coprod.inr ≫ after hD f (coprod.inr ≫ (L (Z ⨿ Y)).defined))

/-- **The unaffected summand never enters the interface.** -/
theorem valid_superpose_left {z : T ⟶ Z} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y : T ⟶ Z ⨿ Y} :
    Valid (superpose Z hD f) ((z ≫ coprod.inl) ≫ coprod.inl) l y ↔
      l = toUnit T ≫ ListObject.nil ρ 𝒩 U ∧ y = z ≫ coprod.inl :=
  valid_of_exits (by
    rw [Exits, superpose, Category.assoc, coprod.inl_desc, Category.assoc, coprod.inl_desc]
    simp only [Category.assoc])

/-- **The histories in the other summand are unchanged.** -/
theorem valid_superpose_right {x : T ⟶ X} {l : T ⟶ ListObject.obj ρ 𝒩 U} {y' : T ⟶ Z ⨿ Y} :
    Valid (superpose Z hD f) ((x ≫ coprod.inr) ≫ coprod.inl) l y' ↔
      ∃ y : T ⟶ Y, Valid f (x ≫ coprod.inl) l y ∧ y' = y ≫ coprod.inr := by
  have e : Valid (superpose Z hD f) ((x ≫ coprod.inr) ≫ coprod.inl) l y' ↔
      Valid (after hD f (coprod.inr ≫ (L (Z ⨿ Y)).defined)) (x ≫ coprod.inl) l y' := by
    refine valid_congr ?_ ?_
    · rw [superpose, coprod.inr_desc]
    · rw [superpose, Category.assoc, coprod.inl_desc, Category.assoc, coprod.inr_desc,
        Category.assoc]
  rw [e, valid_after]
  refine exists_congr fun y => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ((cancel_mono (L (Z ⨿ Y)).defined).mp ((Category.assoc ..).trans h)).symm
  · rw [h, Category.assoc]

/-- **Superposing**, by comparison of histories. -/
theorem traceMap_superpose (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    traceMap hD hb hN (superpose Z hD f) = kmap hD (L Z).defined (traceMap hD hb hN f) := by
  refine coprod.hom_ext ?_ ?_
  · refine PartialMapClassifier.hom_ext _ fun z y => ?_
    rw [← Category.assoc, ← Category.assoc, traceMap_iff, kmap_inl]
    constructor
    · rintro ⟨l, h⟩
      exact ⟨z, rfl, ((valid_superpose_left Z hD f).mp h).2⟩
    · rintro ⟨z', hz, h⟩
      obtain rfl := (cancel_mono _).mp hz
      exact ⟨_, (valid_superpose_left Z hD f).mpr ⟨rfl, h⟩⟩
  · refine PartialMapClassifier.hom_ext _ fun x y' => ?_
    rw [← Category.assoc, ← Category.assoc, traceMap_iff, kmap_inr]
    constructor
    · rintro ⟨l, h⟩
      obtain ⟨y, h, hy⟩ := (valid_superpose_right Z hD f).mp h
      exact ⟨y, (traceMap_iff hD hb hN f x y).mpr ⟨l, h⟩, hy⟩
    · rintro ⟨y, h, hy⟩
      obtain ⟨l, h⟩ := (traceMap_iff hD hb hN f x y).mp h
      exact ⟨l, (valid_superpose_right Z hD f).mpr ⟨y, h, hy⟩⟩

end Superposing

/-! ## Yanking -/

section Yanking

variable (L U) in
/-- The symmetry `U + U → U + U`. -/
def swap : U ⨿ U ⟶ (L (U ⨿ U)).obj :=
  coprod.desc (coprod.inr ≫ (L (U ⨿ U)).defined) (coprod.inl ≫ (L (U ⨿ U)).defined)

/-- **The symmetry has exactly an entry and an exit with the same value.** -/
theorem valid_swap {x y : T ⟶ U} {l : T ⟶ ListObject.obj ρ 𝒩 U} :
    Valid (swap L U) (x ≫ coprod.inl) l y ↔
      l = lift x (toUnit T ≫ ListObject.nil ρ 𝒩 U) ≫ ListObject.cons ∧ y = x := by
  have h : Valid (𝒩 := 𝒩) (swap L U) (x ≫ coprod.inl)
      (lift x (toUnit T ≫ ListObject.nil ρ 𝒩 U) ≫ ListObject.cons) x := by
    rw [valid_cons, valid_nil]
    constructor
    · rw [Enters, swap, Category.assoc, coprod.inl_desc, Category.assoc]
    · rw [Exits, swap, Category.assoc, coprod.inr_desc, Category.assoc]
  exact ⟨fun h' => valid_unique h' h, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]; exact h⟩

/-- **Yanking**: the trace of the symmetry is the identity. -/
theorem traceMap_swap (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : traceMap hD hb hN (swap L U) = (L U).defined := by
  refine PartialMapClassifier.hom_ext _ fun x y => ?_
  rw [traceMap_iff]
  constructor
  · rintro ⟨l, h⟩
    rw [(valid_swap.mp h).2]
  · intro h
    exact ⟨_, valid_swap.mpr ⟨rfl, ((cancel_mono _).mp h).symm⟩⟩

end Yanking

end TraceHistory

end EffectiveDomainTheory
