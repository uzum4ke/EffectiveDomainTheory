import EffectiveDomainTheory.Foundations.InternalLogic

/-!
# The indexed truth-value base of Ω-enrichment

In context Γ an Ω-value is a subobject of Γ. An implication between Ω-values
is an inclusion, tensor is intersection, the unit is top, and joins are
internal existential images. A witness for a join is local on a regular cover.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.IndexedLogic

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable {A B S T X Y Γ Δ : C}

abbrev pull (f : Γ ⟶ Δ) (P : Subobject Δ) : Subobject Γ :=
  (Subobject.pullback f).obj P

@[simp] theorem holds_pull (f : Γ ⟶ Δ) (P : Subobject Δ) (x : T ⟶ Γ) :
    (pull f P).Factors x ↔ P.Factors (x ≫ f) :=
  pullback_factors_iff f P x

@[simp] theorem holds_inf (P Q : Subobject Γ) (x : T ⟶ Γ) :
    (P ⊓ Q).Factors x ↔ P.Factors x ∧ Q.Factors x :=
  Subobject.inf_factors x

omit [Regular C] in
@[simp] theorem holds_top (x : T ⟶ Γ) : (⊤ : Subobject Γ).Factors x := by
  rw [Subobject.top_eq_id, Subobject.mk_factors_iff]
  exact ⟨x, Category.comp_id _⟩

omit [Regular C] in
theorem holds_precomp {P : Subobject Γ} {x : T ⟶ Γ} (h : P.Factors x) (e : S ⟶ T) :
    P.Factors (e ≫ x) := by
  obtain ⟨a, rfl⟩ := (factors_iff_arrow P x).mp h
  exact (factors_iff_arrow ..).mpr ⟨e ≫ a, Category.assoc ..⟩

omit [Regular C] in
theorem le_iff_holds {P Q : Subobject Γ} :
    P ≤ Q ↔ ∀ ⦃T : C⦄ (x : T ⟶ Γ), P.Factors x → Q.Factors x :=
  ⟨fun h _ x => Subobject.factors_of_le x h,
    fun h => Subobject.le_of_factors (h P.arrow (Subobject.factors_self P))⟩

omit [Regular C] in
theorem eq_of_holds {P Q : Subobject Γ}
    (h : ∀ ⦃T : C⦄ (x : T ⟶ Γ), P.Factors x ↔ Q.Factors x) : P = Q :=
  le_antisymm (le_iff_holds.mpr fun _ x => (h x).mp) (le_iff_holds.mpr fun _ x => (h x).mpr)

theorem holds_of_cover {P : Subobject Γ} {x : T ⟶ Γ}
    (e : S ⟶ T) [IsRegularEpi e] (h : P.Factors (e ≫ x)) : P.Factors x := by
  obtain ⟨a, ha⟩ := (factors_iff_arrow ..).mp h
  exact (factors_iff_arrow ..).mpr (EffectiveTopos.exists_desc_of_mono e P.arrow a x ha)

/-- A local proof uses a regular cover of the current context. -/
def Locally (T : C) (P : ∀ ⦃S : C⦄, (S ⟶ T) → Prop) : Prop :=
  ∃ (S : C) (e : S ⟶ T), IsRegularEpi e ∧ P e

theorem Locally.here {P : ∀ ⦃S : C⦄, (S ⟶ T) → Prop} (h : P (𝟙 T)) :
    Locally T P := ⟨_, 𝟙 _, inferInstance, h⟩

omit [Regular C] in
theorem Locally.map {P Q : ∀ ⦃S : C⦄, (S ⟶ T) → Prop}
    (h : Locally T P) (f : ∀ ⦃S : C⦄ (e : S ⟶ T), P e → Q e) : Locally T Q := by
  obtain ⟨S, e, he, h⟩ := h
  exact ⟨S, e, he, f e h⟩

theorem Locally.bind {P Q : ∀ ⦃S : C⦄, (S ⟶ T) → Prop}
    (h : Locally T P)
    (f : ∀ ⦃S : C⦄ (e : S ⟶ T), P e → Locally S (fun _ d => Q (d ≫ e))) : Locally T Q := by
  obtain ⟨S, e, he, h⟩ := h
  obtain ⟨V, d, hd, hdQ⟩ := f e h
  exact ⟨V, d ≫ e, inferInstance, hdQ⟩

theorem locally_holds_iff (P : Subobject Γ) (x : T ⟶ Γ) :
    Locally T (fun _ e => P.Factors (e ≫ x)) ↔ P.Factors x := by
  exact ⟨fun ⟨_, e, he, h⟩ => holds_of_cover e h,
    fun h => Locally.here (by simpa only [Category.id_comp] using h)⟩

theorem holds_exists (f : X ⟶ Γ) (P : Subobject X) (x : T ⟶ Γ) :
    ((Subobject.«exists» f).obj P).Factors x ↔
      Locally T (fun S e => ∃ a : S ⟶ X, a ≫ f = e ≫ x ∧ P.Factors a) := by
  rw [Subobject.exists_eq_imageSubobject]
  let g := P.arrow ≫ f
  have : IsRegularEpi (factorThruImageSubobject g) := by
    unfold factorThruImageSubobject
    infer_instance
  constructor
  · intro h
    let h' := (imageSubobject g).factorThru x h
    let rep := localRepresentative (factorThruImageSubobject g) h'
    refine ⟨rep.context, rep.cover, rep.isRegularEpi, rep.representative ≫ P.arrow, ?_, ?_⟩
    · calc
        (rep.representative ≫ P.arrow) ≫ f = rep.representative ≫ g := Category.assoc ..
        _ = rep.representative ≫ factorThruImageSubobject g ≫ (imageSubobject g).arrow :=
          congrArg (rep.representative ≫ ·) (imageSubobject_arrow_comp g).symm
        _ = rep.cover ≫ x := by
          rw [← Category.assoc, rep.comm, Category.assoc, Subobject.factorThru_arrow]
    · exact Subobject.factors_comp_arrow rep.representative
  · rintro ⟨S, e, he, a, ha, hP⟩
    apply holds_of_cover e
    refine (factors_iff_arrow ..).mpr ⟨P.factorThru a hP ≫ factorThruImageSubobject g, ?_⟩
    simp only [Category.assoc, imageSubobject_arrow_comp, g, Subobject.factorThru_arrow_assoc, ha]

variable [CartesianMonoidalCategory C]

abbrev existsOn (X : C) (P : Subobject (X ⊗ Γ)) : Subobject Γ :=
  (Subobject.«exists» (snd X Γ)).obj P

theorem holds_existsOn (P : Subobject (X ⊗ Γ)) (x : T ⟶ Γ) :
    (existsOn X P).Factors x ↔
      Locally T (fun S e => ∃ a : S ⟶ X, P.Factors (lift a (e ≫ x))) := by
  rw [holds_exists]
  constructor
  · intro h
    refine h.map (fun _ e ⟨a, ha, hP⟩ => ⟨a ≫ fst X Γ, ?_⟩)
    have h : lift (a ≫ fst X Γ) (e ≫ x) = a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ha]
    rw [h]
    exact hP
  · intro h
    exact h.map (fun _ e ⟨a, ha⟩ => ⟨lift a (e ≫ x), lift_snd .., ha⟩)

variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)

abbrev forallOn (X : C) (P : Subobject (X ⊗ Γ)) : Subobject Γ :=
  forallAlong ρ (snd X Γ) P

theorem holds_forall (f : X ⟶ Γ) (P : Subobject X) (x : T ⟶ Γ) :
    (forallAlong ρ f P).Factors x ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ X), a ≫ f = e ≫ x → P.Factors a := by
  rw [factors_forallAlong]
  exact ⟨fun h _ e a he => by
    simpa only [pullback.lift_fst] using holds_precomp h (pullback.lift a e he),
    fun h => h (pullback.snd _ _) (pullback.fst _ _) pullback.condition⟩

theorem holds_forallOn (P : Subobject (X ⊗ Γ)) (x : T ⟶ Γ) :
    (forallOn ρ X P).Factors x ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ X), P.Factors (lift a (e ≫ x)) := by
  rw [holds_forall]
  constructor
  · intro h S e a
    exact h e (lift a (e ≫ x)) (lift_snd ..)
  · intro h S e a he
    have hLift : lift (a ≫ fst X Γ) (e ≫ x) = a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [he]
    exact hLift ▸ h e (a ≫ fst X Γ)

/-- The residual of the fiberwise truth tensor. -/
def implies (P Q : Subobject Γ) : Subobject Γ := forallAlong ρ P.arrow (pull P.arrow Q)

theorem inf_le_iff (P Q R : Subobject Γ) : P ⊓ Q ≤ R ↔ P ≤ implies ρ Q R := by
  rw [implies, ← forallAlong_adj, ← (Subobject.existsPullbackAdj Q.arrow).gc]
  rw [Subobject.exists_pullback_eq_inf_of_mono, Subobject.mk_arrow]

@[simp] theorem holds_implies (P Q : Subobject Γ) (x : T ⟶ Γ) :
    (implies ρ P Q).Factors x ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → Q.Factors (e ≫ x) := by
  rw [implies, holds_forall]
  constructor
  · intro h S e he
    let a := P.factorThru (e ≫ x) he
    exact P.factorThru_arrow _ he ▸ (holds_pull _ _ _).mp (h e a (P.factorThru_arrow _ he))
  · intro h S e a he
    apply (holds_pull ..).mpr
    rw [he]
    exact h e (he ▸ Subobject.factors_comp_arrow a)

/-- Inclusion of two predicate families as a predicate of their parameters. -/
abbrev includesOn (X : C) (P Q : Subobject (X ⊗ Γ)) : Subobject Γ :=
  forallOn ρ X (implies ρ P Q)

theorem holds_includesOn (P Q : Subobject (X ⊗ Γ)) (x : T ⟶ Γ) :
    (includesOn ρ X P Q).Factors x ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ X),
        P.Factors (lift a (e ≫ x)) → Q.Factors (lift a (e ≫ x)) := by
  rw [holds_forallOn]
  constructor
  · intro h S e a hP
    exact (holds_implies ..).mp (h e a) (𝟙 S) (by simpa only [Category.id_comp])
      |> fun hQ => by simpa only [Category.id_comp] using hQ
  · intro h S e a
    apply (holds_implies ..).mpr
    intro V d hP
    simp only [comp_lift] at hP ⊢
    simpa only [Category.assoc] using h (d ≫ e) (d ≫ a) (by simpa only [Category.assoc] using hP)

omit [MonoidalClosed C] in
theorem existsOn_substitute (f : Γ ⟶ Δ) (P : Subobject (X ⊗ Δ)) :
    pull f (existsOn X P) = existsOn X (pull (X ◁ f) P) :=
  EffectiveTopos.subobject_exists_beckChevalley (projection_pullback X f) P

theorem forallOn_substitute (f : Γ ⟶ Δ) (P : Subobject (X ⊗ Δ)) :
    pull f (forallOn ρ X P) = forallOn ρ X (pull (X ◁ f) P) :=
  forallAlong_substitute ρ (projection_pullback X f) P

omit [MonoidalClosed C] in
theorem existsOn_inf (P : Subobject (X ⊗ Γ)) (Q : Subobject Γ) :
    existsOn X (P ⊓ pull (snd X Γ) Q) = existsOn X P ⊓ Q :=
  Regular.exists_inf_pullback_eq_exists_inf (snd X Γ) P Q

end EffectiveDomainTheory.IndexedLogic
