import EffectiveDomainTheory.Foundations.DecidableLogic

/-!
# Finite sums of objects (§34.2, preliminaries)

§34.2 onwards uses the finite sums of the ambient topos `E`: the branches
`P = P_Y + P_X` of a partial map into `Y + X`, disjoint sums of internal posets, and case analysis
on generalized elements of a sum. They are constructed here from the truth values and powers of
`E`; nothing is assumed about colimits.

* `0 = {∗ : 1 | ⊥}` is initial (`FiniteSums.zeroIsInitial`). A context is degenerate, in the sense
  that every truth value holds in it, exactly when it is initial
  (`FiniteSums.degenerate_iff_isInitial`).
* `FiniteSums.IsDisjointUnion ρ i j`: the monos `i : X → U` and `j : Y → U` are disjoint and
  jointly cover `U`. Then `U` is a coproduct of `X` and `Y` (`IsDisjointUnion.isColimit`): the
  copairing of `f` and `g` is the unique value of the relation
  `(u = i x ∧ z = f x) ∨ (u = j y ∧ z = g y)`. Disjoint unions are stable under pullback
  (`IsDisjointUnion.of_isPullback`), and `IsDisjointUnion.cases` is the internal case analysis
  `u = i x ∨ u = j y`.
* `X + Y = {(A, B) : P(X) × P(Y) | (∃x. A = {x} ∧ B = ∅) ∨ (∃y. A = ∅ ∧ B = {y})}` is a disjoint
  union of `X` and `Y` (`FiniteSums.sum_isDisjointUnion`). Hence `E` has finite coproducts
  (`FiniteSums.hasFiniteCoproducts`), every coproduct is a disjoint union
  (`FiniteSums.isDisjointUnion_of_isColimit`), and `E` is extensive
  (`FiniteSums.finitaryExtensive`).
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
variable {S T U V W X Y Z X' Y' Γ Δ : C}

namespace FiniteSums

/-! ## The initial object -/

/-- All arrows out of a degenerate context are equal. -/
theorem eq_of_degenerate (h : Truth.Degenerate ρ T) (f g : T ⟶ X) : f = g := by
  have k := h.factors (equalizerSubobject f g) (𝟙 T)
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k

/-- A degenerate context has an arrow to every object: locally there is one, and the cover is
an isomorphism. -/
theorem exists_hom_of_degenerate (h : Truth.Degenerate ρ T) (X : C) : Nonempty (T ⟶ X) := by
  obtain ⟨S, e, _, a, -⟩ := (holds_existsOn (⊤ : Subobject (X ⊗ T)) (𝟙 T)).mp (h.factors _ _)
  have : Mono e := ⟨fun x y _ => eq_of_degenerate (h.comp (x ≫ e)) x y⟩
  exact ⟨uniqueValue e a⟩

/-- A degenerate context is initial. -/
def isInitialOfDegenerate (h : Truth.Degenerate ρ T) : IsInitial T :=
  IsInitial.ofUniqueHom (fun X => (exists_hom_of_degenerate h X).some)
    fun _ _ => eq_of_degenerate h _ _

variable (ρ)

/-- `0 = {∗ : 1 | ⊥}`. -/
def zero : C := (Truth.falsum ρ (𝟙_ C) : C)

theorem zero_degenerate : Truth.Degenerate ρ (zero ρ) :=
  (Truth.holds_falsum ρ _).mp (Subobject.factors_self (Truth.falsum ρ (𝟙_ C)))

/-- **`0` is initial.** -/
def zeroIsInitial : IsInitial (zero ρ) := isInitialOfDegenerate (zero_degenerate ρ)

variable {ρ}

/-- An initial object is a degenerate context. -/
theorem degenerate_of_isInitial (h : IsInitial T) : Truth.Degenerate ρ T :=
  (zero_degenerate ρ).comp (h.to (zero ρ))

theorem degenerate_iff_isInitial : Truth.Degenerate ρ T ↔ Nonempty (IsInitial T) :=
  ⟨fun h => ⟨isInitialOfDegenerate h⟩, fun ⟨h⟩ => degenerate_of_isInitial h⟩

/-! ## Case analysis along a disjunction -/

/-- Elimination of a disjunction into a predicate. -/
theorem disj_cases {P Q : Subobject Γ} {x : T ⟶ Γ} (h : (Truth.disj ρ P Q).Factors x)
    {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), Q.Factors (e ≫ x) → R.Factors (e ≫ w)) : R.Factors w := by
  have k := (Truth.holds_disj P Q x).mp h (𝟙 T) (Truth.name ρ (pull w R))
    (fun S e he => (Truth.holds_name ρ _ e).mpr ((holds_pull ..).mpr
      (h₁ e (by simpa only [Category.id_comp] using he))))
    (fun S e he => (Truth.holds_name ρ _ e).mpr ((holds_pull ..).mpr
      (h₂ e (by simpa only [Category.id_comp] using he))))
  have k' : (pull w R).Factors (𝟙 T) :=
    (Truth.holds_name ρ _ (𝟙 T)).mp (by rwa [Category.id_comp])
  rwa [holds_pull, Category.id_comp] at k'

/-! ## Disjoint unions -/

variable (ρ) in
/-- `U` is the disjoint union of the subobjects `i : X → U` and `j : Y → U`. -/
structure IsDisjointUnion (i : X ⟶ U) (j : Y ⟶ U) : Prop where
  mono_left : Mono i
  mono_right : Mono j
  /-- No element lies in both. -/
  disjoint : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y), x ≫ i = y ≫ j → Truth.Degenerate ρ T
  /-- A predicate which holds on both holds everywhere. -/
  cover : ∀ R : Subobject U, R.Factors i → R.Factors j → R = ⊤

namespace IsDisjointUnion

variable {i : X ⟶ U} {j : Y ⟶ U}

/-- **Internal case analysis** `z = i x ∨ z = j y`, for a generalized element `z` of `U`. -/
theorem cases (h : IsDisjointUnion ρ i j) (z : T ⟶ U) {R : Subobject Γ} {w : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), e ≫ z = x ≫ i → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), e ≫ z = y ≫ j → R.Factors (e ≫ w)) :
    R.Factors w := by
  have k : forallAlong ρ z (pull w R) = ⊤ := h.cover _
    ((factors_forallAlong ..).mpr ((holds_pull ..).mpr (h₁ _ _ pullback.condition)))
    ((factors_forallAlong ..).mpr ((holds_pull ..).mpr (h₂ _ _ pullback.condition)))
  have k' : (⊤ : Subobject T) ≤ pull w R := by
    rw [← Subobject.pullback_top z]
    exact (forallAlong_adj ρ z _ _).mpr k.ge
  have := le_iff_holds.mp k' (𝟙 T) (IndexedLogic.holds_top _)
  rwa [holds_pull, Category.id_comp] at this

/-- Equality of arrows is tested on the two cases. -/
theorem hom_ext_cases (h : IsDisjointUnion ρ i j) (z : T ⟶ U) {f g : T ⟶ Z}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), e ≫ z = x ≫ i → e ≫ f = e ≫ g)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), e ≫ z = y ≫ j → e ≫ f = e ≫ g) : f = g := by
  have k := h.cases z (R := equalizerSubobject f g) (w := 𝟙 T)
    (fun S e x hx => by
      rw [equalizerSubobject_factors_iff, Category.comp_id]; exact h₁ e x hx)
    (fun S e y hy => by
      rw [equalizerSubobject_factors_iff, Category.comp_id]; exact h₂ e y hy)
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at k

/-- Degeneracy is tested on the two cases. -/
theorem degenerate_cases (h : IsDisjointUnion ρ i j) (z : T ⟶ U)
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), e ≫ z = x ≫ i → Truth.Degenerate ρ S)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), e ≫ z = y ≫ j → Truth.Degenerate ρ S) :
    Truth.Degenerate ρ T :=
  (Truth.holds_falsum ρ (𝟙 T)).mp (h.cases z
    (fun _ e x hx => (Truth.holds_falsum ρ _).mpr (h₁ e x hx))
    (fun _ e y hy => (Truth.holds_falsum ρ _).mpr (h₂ e y hy)))

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem symm (h : IsDisjointUnion ρ i j) : IsDisjointUnion ρ j i where
  mono_left := h.mono_right
  mono_right := h.mono_left
  disjoint _ y x e := h.disjoint x y e.symm
  cover R hj hi := h.cover R hi hj

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Transport along an isomorphism of the total object. -/
theorem of_iso (h : IsDisjointUnion ρ i j) (e : U ≅ V) :
    IsDisjointUnion ρ (i ≫ e.hom) (j ≫ e.hom) where
  mono_left := have := h.mono_left; inferInstance
  mono_right := have := h.mono_right; inferInstance
  disjoint _ x y k := h.disjoint x y ((cancel_mono e.hom).mp (by
    rw [Category.assoc, Category.assoc, k]))
  cover R hi hj := by
    have k := h.cover (pull e.hom R) ((holds_pull ..).mpr hi) ((holds_pull ..).mpr hj)
    refine eq_top_iff.mpr (le_iff_holds.mpr fun S x _ => ?_)
    have := (holds_pull e.hom R (x ≫ e.inv)).mp (k ▸ IndexedLogic.holds_top _)
    rwa [Category.assoc, e.inv_hom_id, Category.comp_id] at this

/-- **Disjoint unions are stable under change of context.** -/
theorem of_isPullback (h : IsDisjointUnion ρ i j) {z : V ⟶ U} {a : X' ⟶ X} {i' : X' ⟶ V}
    {b : Y' ⟶ Y} {j' : Y' ⟶ V} (sq₁ : IsPullback i' a z i) (sq₂ : IsPullback j' b z j) :
    IsDisjointUnion ρ i' j' where
  mono_left := ⟨fun f g k => sq₁.hom_ext k (by
    have := h.mono_left
    rw [← cancel_mono i, Category.assoc, Category.assoc, ← sq₁.w, reassoc_of% k])⟩
  mono_right := ⟨fun f g k => sq₂.hom_ext k (by
    have := h.mono_right
    rw [← cancel_mono j, Category.assoc, Category.assoc, ← sq₂.w, reassoc_of% k])⟩
  disjoint _ x y k := h.disjoint (x ≫ a) (y ≫ b) (by
    rw [Category.assoc, Category.assoc, ← sq₁.w, ← sq₂.w, reassoc_of% k])
  cover R hi hj := eq_top_iff.mpr (le_iff_holds.mpr fun S v _ => h.cases (v ≫ z)
    (fun W e x hx => by
      obtain ⟨l, hl, -⟩ := sq₁.exists_lift (e ≫ v) x (by rw [Category.assoc, hx])
      rw [← hl]; exact holds_precomp hi l)
    (fun W e y hy => by
      obtain ⟨l, hl, -⟩ := sq₂.exists_lift (e ≫ v) y (by rw [Category.assoc, hy])
      rw [← hl]; exact holds_precomp hj l))

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A map whose image contains both parts is a cover. -/
theorem isRegularEpi_of_factors (h : IsDisjointUnion ρ i j) (s : W ⟶ U) {a : X ⟶ W} {b : Y ⟶ W}
    (ha : a ≫ s = i) (hb : b ≫ s = j) : IsRegularEpi s := by
  have key : ∀ {P : C} (c : P ⟶ W), (imageSubobject s).Factors (c ≫ s) := fun c =>
    (factors_iff_arrow ..).mpr ⟨c ≫ factorThruImageSubobject s, by
      rw [Category.assoc, imageSubobject_arrow_comp]⟩
  have ht := h.cover (imageSubobject s) (ha ▸ key a) (hb ▸ key b)
  have : IsIso (imageSubobject s).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr ht
  have : IsRegularEpi (factorThruImageSubobject s) := by
    unfold factorThruImageSubobject
    infer_instance
  rw [← imageSubobject_arrow_comp s]
  infer_instance

section Desc

variable (ρ) in
/-- The relation `(u = i x ∧ z = f x) ∨ (u = j y ∧ z = g y)`. -/
private def copairing (i : X ⟶ U) (j : Y ⟶ U) [Mono i] [Mono j] (f : X ⟶ Z) (g : Y ⟶ Z) :
    Subobject (U ⊗ Z) :=
  haveI : Mono (lift i f) := mono_of_mono_fac (lift_fst i f)
  haveI : Mono (lift j g) := mono_of_mono_fac (lift_fst j g)
  Truth.disj ρ (Subobject.mk (lift i f)) (Subobject.mk (lift j g))

private theorem copairing_left [Mono i] [Mono j] (f : X ⟶ Z) (g : Y ⟶ Z) :
    (copairing ρ i j f g).Factors (lift i f) :=
  Truth.disj_inl _ (by
    have : Mono (lift i f) := mono_of_mono_fac (lift_fst i f)
    exact Subobject.mk_factors_self _)

private theorem copairing_right [Mono i] [Mono j] (f : X ⟶ Z) (g : Y ⟶ Z) :
    (copairing ρ i j f g).Factors (lift j g) :=
  Truth.disj_inr _ (by
    have : Mono (lift j g) := mono_of_mono_fac (lift_fst j g)
    exact Subobject.mk_factors_self _)

private theorem copairing_cases [Mono i] [Mono j] {f : X ⟶ Z} {g : Y ⟶ Z} {t : T ⟶ U ⊗ Z}
    (h : (copairing ρ i j f g).Factors t) {R : Subobject Δ} {w : T ⟶ Δ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), e ≫ t = lift (x ≫ i) (x ≫ f) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ Y), e ≫ t = lift (y ≫ j) (y ≫ g) → R.Factors (e ≫ w)) :
    R.Factors w :=
  haveI : Mono (lift i f) := mono_of_mono_fac (lift_fst i f)
  haveI : Mono (lift j g) := mono_of_mono_fac (lift_fst j g)
  disj_cases h
    (fun S e he => by
      obtain ⟨x, hx⟩ := (Subobject.mk_factors_iff _ _).mp he
      exact h₁ e x (by rw [← comp_lift]; exact hx.symm))
    (fun S e he => by
      obtain ⟨y, hy⟩ := (Subobject.mk_factors_iff _ _).mp he
      exact h₂ e y (by rw [← comp_lift]; exact hy.symm))

/-- The copairing relation is functional. -/
private theorem copairing_functional [Mono i] [Mono j] (h : IsDisjointUnion ρ i j)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    {p q : T ⟶ U ⊗ Z} (hp : (copairing ρ i j f g).Factors p)
    (hq : (copairing ρ i j f g).Factors q) (hpq : p ≫ fst U Z = q ≫ fst U Z) :
    p ≫ snd U Z = q ≫ snd U Z := by
  have K : ∀ ⦃S : C⦄ (e : S ⟶ T) ⦃S' : C⦄ (e' : S' ⟶ S),
      (e' ≫ e ≫ p) ≫ fst U Z = (e' ≫ e ≫ q) ≫ fst U Z := fun S e S' e' => by
    simp only [Category.assoc, hpq]
  have goal : ∀ ⦃S : C⦄ (e : S ⟶ T) ⦃S' : C⦄ (e' : S' ⟶ S),
      (e' ≫ e ≫ p) ≫ snd U Z = (e' ≫ e ≫ q) ≫ snd U Z →
      (equalizerSubobject (p ≫ snd U Z) (q ≫ snd U Z)).Factors (e' ≫ e ≫ 𝟙 T) :=
    fun S e S' e' k => by
      rw [equalizerSubobject_factors_iff]
      simpa only [Category.assoc, Category.id_comp] using k
  have key : (equalizerSubobject (p ≫ snd U Z) (q ≫ snd U Z)).Factors (𝟙 T) := by
    refine copairing_cases (t := p) hp (fun S e x hx => ?_) (fun S e y hy => ?_) <;>
    refine copairing_cases (t := e ≫ q) (holds_precomp hq e)
      (fun S' e' x' hx' => ?_) (fun S' e' y' hy' => ?_)
    · have k := K e e'
      rw [hx, hx', comp_lift, lift_fst, lift_fst, ← Category.assoc, cancel_mono] at k
      refine goal e e' ?_
      rw [hx, hx', comp_lift, lift_snd, lift_snd, ← Category.assoc, k]
    · have k := K e e'
      rw [hx, hy', comp_lift, lift_fst, lift_fst, ← Category.assoc] at k
      exact (h.disjoint _ _ k).factors _ _
    · have k := K e e'
      rw [hy, hx', comp_lift, lift_fst, lift_fst, ← Category.assoc] at k
      exact (h.disjoint _ _ k.symm).factors _ _
    · have k := K e e'
      rw [hy, hy', comp_lift, lift_fst, lift_fst, ← Category.assoc, cancel_mono] at k
      refine goal e e' ?_
      rw [hy, hy', comp_lift, lift_snd, lift_snd, ← Category.assoc, k]
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

/-- **The copairing** of `f` and `g` out of a disjoint union, as a unique value. -/
theorem exists_desc (h : IsDisjointUnion ρ i j) (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ k : U ⟶ Z, i ≫ k = f ∧ j ≫ k = g := by
  have := h.mono_left
  have := h.mono_right
  let G := copairing ρ i j f g
  let s : (G : C) ⟶ U := G.arrow ≫ fst U Z
  have hl : G.factorThru _ (copairing_left f g) ≫ s = i := by
    rw [Subobject.factorThru_arrow_assoc, lift_fst]
  have hr : G.factorThru _ (copairing_right f g) ≫ s = j := by
    rw [Subobject.factorThru_arrow_assoc, lift_fst]
  have : IsRegularEpi s := h.isRegularEpi_of_factors s hl hr
  have : Mono s := ⟨fun {T} a b hab => by
    have hab' : (a ≫ G.arrow) ≫ fst U Z = (b ≫ G.arrow) ≫ fst U Z := by
      simpa only [Category.assoc] using hab
    rw [← cancel_mono G.arrow]
    exact CartesianMonoidalCategory.hom_ext _ _ hab'
      (h.copairing_functional f g (Subobject.factors_comp_arrow a)
        (Subobject.factors_comp_arrow b) hab')⟩
  refine ⟨uniqueValue s (G.arrow ≫ snd U Z), ?_, ?_⟩
  · rw [← hl, Category.assoc, uniqueValue_spec, Subobject.factorThru_arrow_assoc, lift_snd]
  · rw [← hr, Category.assoc, uniqueValue_spec, Subobject.factorThru_arrow_assoc, lift_snd]

/-- Arrows out of a disjoint union are determined on its parts. -/
theorem hom_ext (h : IsDisjointUnion ρ i j) {f g : U ⟶ Z} (h₁ : i ≫ f = i ≫ g)
    (h₂ : j ≫ f = j ≫ g) : f = g :=
  h.hom_ext_cases (𝟙 U)
    (fun S e x hx => by
      rw [Category.comp_id] at hx; rw [hx, Category.assoc, Category.assoc, h₁])
    (fun S e y hy => by
      rw [Category.comp_id] at hy; rw [hy, Category.assoc, Category.assoc, h₂])

/-- **A disjoint union is a coproduct.** -/
def isColimit (h : IsDisjointUnion ρ i j) : IsColimit (BinaryCofan.mk i j) :=
  BinaryCofan.IsColimit.mk _ (fun f g => (h.exists_desc f g).choose)
    (fun f g => (h.exists_desc f g).choose_spec.1) (fun f g => (h.exists_desc f g).choose_spec.2)
    (fun f g _ h₁ h₂ => h.hom_ext (h₁.trans (h.exists_desc f g).choose_spec.1.symm)
      (h₂.trans (h.exists_desc f g).choose_spec.2.symm))

end Desc

end IsDisjointUnion

/-! ## Existence of binary sums -/

section Sum

/-- `x ∈ A`, for a generalized element `A` of `P(X)`. -/
private abbrev MemPow (x : T ⟶ X) (A : T ⟶ Power (Ω := Ω) X) : Prop :=
  (family ρ A).Factors (lift x (𝟙 T))

variable (ρ) in
/-- `x ↦ {x}`. -/
private def singleton (X : C) : X ⟶ Power (Ω := Ω) X := classify ρ (graph (𝟙 X))

variable (ρ) in
/-- `∅`. -/
private def emptySet (X : C) : 𝟙_ C ⟶ Power (Ω := Ω) X := classify ρ (Truth.falsum ρ (X ⊗ 𝟙_ C))

private theorem mem_singleton (x y : T ⟶ X) :
    MemPow (ρ := ρ) x (y ≫ singleton ρ X) ↔ x = y := by
  rw [MemPow, family_substitute, singleton, family_classify]
  refine (holds_pull ..).trans ?_
  rw [lift_whiskerLeft, Category.id_comp, graph, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨h, hh⟩
    have hh : h ≫ lift (𝟙 X) (𝟙 X) = lift x y := hh
    have h₁ := congrArg (· ≫ fst X X) hh
    have h₂ := congrArg (· ≫ snd X X) hh
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    exact h₁.symm.trans h₂
  · rintro rfl
    exact ⟨x, show x ≫ lift (𝟙 X) (𝟙 X) = _ by rw [comp_lift, Category.comp_id]⟩

private theorem mem_emptySet (x : T ⟶ X) :
    MemPow (ρ := ρ) x (toUnit T ≫ emptySet ρ X) ↔ Truth.Degenerate ρ T := by
  rw [MemPow, family_substitute, emptySet, family_classify]
  exact (holds_pull ..).trans (Truth.holds_falsum ρ _)

variable (ρ) in
/-- `x ↦ ({x}, ∅)`. -/
private def left (X Y : C) : X ⟶ Power (Ω := Ω) X ⊗ Power (Ω := Ω) Y :=
  lift (singleton ρ X) (toUnit X ≫ emptySet ρ Y)

variable (ρ) in
/-- `y ↦ (∅, {y})`. -/
private def right (X Y : C) : Y ⟶ Power (Ω := Ω) X ⊗ Power (Ω := Ω) Y :=
  lift (toUnit Y ≫ emptySet ρ X) (singleton ρ Y)

private theorem singleton_injective {x y : T ⟶ X}
    (h : x ≫ singleton ρ X = y ≫ singleton ρ X) : x = y :=
  (mem_singleton x y).mp (h ▸ (mem_singleton x x).mpr rfl)

private instance (X Y : C) : Mono (left ρ X Y) := ⟨fun a b h => singleton_injective (ρ := ρ) (by
  simpa only [left, Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) h)⟩

private instance (X Y : C) : Mono (right ρ X Y) := ⟨fun a b h => singleton_injective (ρ := ρ) (by
  simpa only [right, Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) h)⟩

private theorem left_right_disjoint (x : T ⟶ X) (y : T ⟶ Y)
    (h : x ≫ left ρ X Y = y ≫ right ρ X Y) : Truth.Degenerate ρ T := by
  have k : x ≫ singleton ρ X = toUnit T ≫ emptySet ρ X := by
    have := congrArg (· ≫ fst _ _) h
    simp only [left, right, Category.assoc, lift_fst] at this
    rw [this, ← Category.assoc, comp_toUnit]
  exact (mem_emptySet x).mp (k ▸ (mem_singleton x x).mpr rfl)

variable (ρ) in
private def sumLocus (X Y : C) : Subobject (Power (Ω := Ω) X ⊗ Power (Ω := Ω) Y) :=
  Truth.disj ρ (Subobject.mk (left ρ X Y)) (Subobject.mk (right ρ X Y))

variable (ρ) in
/-- **The sum** `X + Y`, as the union of `{({x}, ∅)}` and `{(∅, {y})}` in `P(X) × P(Y)`. -/
def sum (X Y : C) : C := (sumLocus ρ X Y : C)

variable (ρ) in
/-- The left injection `x ↦ ({x}, ∅)`. -/
def inl (X Y : C) : X ⟶ sum ρ X Y :=
  (sumLocus ρ X Y).factorThru (left ρ X Y) (Truth.disj_inl _ (Subobject.mk_factors_self _))

variable (ρ) in
/-- The right injection `y ↦ (∅, {y})`. -/
def inr (X Y : C) : Y ⟶ sum ρ X Y :=
  (sumLocus ρ X Y).factorThru (right ρ X Y) (Truth.disj_inr _ (Subobject.mk_factors_self _))

private theorem inl_arrow : inl ρ X Y ≫ (sumLocus ρ X Y).arrow = left ρ X Y :=
  Subobject.factorThru_arrow ..

private theorem inr_arrow : inr ρ X Y ≫ (sumLocus ρ X Y).arrow = right ρ X Y :=
  Subobject.factorThru_arrow ..

variable (ρ) in
/-- **`X + Y` is the disjoint union of `X` and `Y`.** -/
theorem sum_isDisjointUnion (X Y : C) : IsDisjointUnion ρ (inl ρ X Y) (inr ρ X Y) where
  mono_left := mono_of_mono_fac inl_arrow
  mono_right := mono_of_mono_fac inr_arrow
  disjoint T x y h := left_right_disjoint (ρ := ρ) x y (by
    rw [← inl_arrow, ← inr_arrow, ← Category.assoc, h, Category.assoc])
  cover R hl hr := eq_top_iff.mpr (le_iff_holds.mpr fun T z _ =>
    disj_cases (x := z ≫ (sumLocus ρ X Y).arrow) (Subobject.factors_comp_arrow z)
      (fun S e he => by
        obtain ⟨x, hx⟩ := (Subobject.mk_factors_iff _ _).mp he
        have hx : x ≫ left ρ X Y = e ≫ z ≫ (sumLocus ρ X Y).arrow := hx
        have k : e ≫ z = x ≫ inl ρ X Y := (cancel_mono (sumLocus ρ X Y).arrow).mp
          ((Category.assoc _ _ _).trans (hx.symm.trans
            ((congrArg (x ≫ ·) inl_arrow.symm).trans (Category.assoc _ _ _).symm)))
        rw [k]; exact holds_precomp hl x)
      (fun S e he => by
        obtain ⟨y, hy⟩ := (Subobject.mk_factors_iff _ _).mp he
        have hy : y ≫ right ρ X Y = e ≫ z ≫ (sumLocus ρ X Y).arrow := hy
        have k : e ≫ z = y ≫ inr ρ X Y := (cancel_mono (sumLocus ρ X Y).arrow).mp
          ((Category.assoc _ _ _).trans (hy.symm.trans
            ((congrArg (y ≫ ·) inr_arrow.symm).trans (Category.assoc _ _ _).symm)))
        rw [k]; exact holds_precomp hr y))

end Sum

/-! ## Finite coproducts and extensivity -/

include ρ

variable (ρ) in
/-- **`E` has finite coproducts.** -/
theorem hasFiniteCoproducts : HasFiniteCoproducts C := by
  have : HasInitial C := (zeroIsInitial ρ).hasInitial
  have h : ∀ {X Y : C}, HasColimit (pair X Y) := fun {X Y} =>
    ⟨⟨⟨_, (sum_isDisjointUnion ρ X Y).isColimit⟩⟩⟩
  have : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimit_pair C
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- **Every coproduct in `E` is a disjoint union.** -/
theorem isDisjointUnion_of_isColimit {c : BinaryCofan X Y} (h : IsColimit c) :
    IsDisjointUnion ρ c.inl c.inr := by
  have hs := sum_isDisjointUnion ρ X Y
  let e := hs.isColimit.coconePointUniqueUpToIso h
  have h₁ : inl ρ X Y ≫ e.hom = c.inl :=
    hs.isColimit.comp_coconePointUniqueUpToIso_hom h ⟨.left⟩
  have h₂ : inr ρ X Y ≫ e.hom = c.inr :=
    hs.isColimit.comp_coconePointUniqueUpToIso_hom h ⟨.right⟩
  have k := hs.of_iso e
  rwa [h₁, h₂] at k

variable (ρ) in
/-- The chosen binary coproducts are disjoint unions. -/
theorem coprod_isDisjointUnion [HasBinaryCoproducts C] (X Y : C) :
    IsDisjointUnion ρ (coprod.inl : X ⟶ X ⨿ Y) (coprod.inr : Y ⟶ X ⨿ Y) :=
  isDisjointUnion_of_isColimit (c := BinaryCofan.mk coprod.inl coprod.inr)
    (coprodIsCoprod X Y)

variable (ρ) in
/-- **`E` is extensive**: coproducts are disjoint and stable under pullback. -/
theorem finitaryExtensive [HasFiniteCoproducts C] : FinitaryExtensive C where
  van_kampen' {X Y} c hc := by
    have h : IsDisjointUnion ρ c.inl c.inr := isDisjointUnion_of_isColimit hc
    have := h.mono_left
    have := h.mono_right
    refine (BinaryCofan.isVanKampen_iff c).mpr fun {X' Y'} c' αX αY f hX hY => ⟨?_, ?_⟩
    · rintro ⟨hc'⟩
      have h' : IsDisjointUnion ρ c'.inl c'.inr := isDisjointUnion_of_isColimit hc'
      have := h'.mono_left
      have := h'.mono_right
      refine ⟨IsPullback.mk' hX.symm (fun W a b k _ => (cancel_mono _).mp k)
        (fun W t x k => ?_), IsPullback.mk' hY.symm (fun W a b k _ => (cancel_mono _).mp k)
        (fun W t y k => ?_)⟩
      · have ht : (Subobject.mk c'.inl).Factors t := h'.cases t
          (fun S e x' hx' => by
            rw [hx']; exact (Subobject.mk_factors_iff _ _).mpr ⟨x', rfl⟩)
          (fun S e y' hy' => by
            refine (h.disjoint (e ≫ x) (y' ≫ αY) ?_).factors _ _
            rw [Category.assoc, ← k, reassoc_of% hy', ← hY, Category.assoc])
        obtain ⟨l, hl⟩ := (Subobject.mk_factors_iff _ _).mp ht
        have hl : l ≫ c'.inl = t := hl
        exact ⟨l, hl, (cancel_mono c.inl).mp (by rw [Category.assoc, hX, reassoc_of% hl, k])⟩
      · have ht : (Subobject.mk c'.inr).Factors t := h'.cases t
          (fun S e x' hx' => by
            refine (h.disjoint (x' ≫ αX) (e ≫ y) ?_).factors _ _
            rw [Category.assoc, Category.assoc, ← k, reassoc_of% hx', hX])
          (fun S e y' hy' => by
            rw [hy']; exact (Subobject.mk_factors_iff _ _).mpr ⟨y', rfl⟩)
        obtain ⟨l, hl⟩ := (Subobject.mk_factors_iff _ _).mp ht
        have hl : l ≫ c'.inr = t := hl
        exact ⟨l, hl, (cancel_mono c.inr).mp (by rw [Category.assoc, hY, reassoc_of% hl, k])⟩
    · rintro ⟨sq₁, sq₂⟩
      exact ⟨IsColimit.ofIsoColimit (h.of_isPullback sq₁ sq₂).isColimit (isoBinaryCofanMk c').symm⟩

end FiniteSums

end EffectiveDomainTheory
