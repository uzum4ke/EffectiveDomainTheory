import EffectiveDomainTheory.OrderTheory.Presheaves

/-!
# The internal frame of upper presheaves

The operations are arrows on the represented presheaf object. Arbitrary
joins are internal unions indexed by the members of a subobject, not
joins over global predicates.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Upper

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}
variable (P : OmegaCat ρ)

abbrev obj := Presheaf.upperObject P
abbrev family := Presheaf.lowerFamily P.opposite
abbrev Mem (p : Γ ⟶ P.carrier) (U : Γ ⟶ (obj P).carrier) := Family.Holds (family P) p U

theorem upper {p q : Γ ⟶ P.carrier} {U : Γ ⟶ (obj P).carrier}
    (h : P.relates p q) (hp : Mem P p U) : Mem P q U :=
  Presheaf.lower_closed P.opposite ((OmegaCat.opposite_relates ..).mpr h) hp

theorem relates_iff (U V : Γ ⟶ (obj P).carrier) :
    (obj P).relates U V ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Mem P x (e ≫ U) → Mem P x (e ≫ V) :=
  Family.inclusion_relates _ U V

theorem separated : (obj P).IsSeparated :=
  Family.restrict_separated (Presheaf.lowerLocus P.opposite)

abbrev IsUpper (F : Subobject (P.carrier ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (j : T ⟶ Γ) (p q : T ⟶ P.carrier),
    P.relates p q → Family.Holds F p j → Family.Holds F q j

def encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsUpper P F) : Γ ⟶ (obj P).carrier :=
  Family.encode (Presheaf.lowerLocus P.opposite) F
    ((Presheaf.lower_classify_iff P.opposite F).mpr fun _ j a b hab hb =>
      h j b a ((OmegaCat.opposite_relates ..).mp hab) hb)

@[simp] theorem mem_encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsUpper P F)
    (p : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) : Mem P p (e ≫ encode P F h) ↔ Family.Holds F p e := by
  change Family.Holds (family P) p (e ≫ encode P F h) ↔ _
  rw [← Family.holds_changeParam, encode, Family.restrict_encode]

theorem ext {U V : Γ ⟶ (obj P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier), Mem P p (e ≫ U) ↔ Mem P p (e ≫ V)) :
    U = V := separated P ((relates_iff ..).mpr fun _ e p => (h e p).mp)
      ((relates_iff ..).mpr fun _ e p => (h e p).mpr)

abbrev principal (P : OmegaCat ρ) : P.carrier ⟶ (obj P).carrier :=
  encode P P.opposite.matrix (by
    intro T j p q h hp
    exact (OmegaCat.opposite_relates ..).mpr (P.trans ((OmegaCat.opposite_relates ..).mp hp) h))

@[simp] theorem mem_principal (p x : Γ ⟶ P.carrier) :
    Mem P p (x ≫ principal P) ↔ P.relates x p := by
  rw [principal, mem_encode]
  exact OmegaCat.opposite_relates P p x

def top : 𝟙_ C ⟶ (obj P).carrier :=
  encode P ⊤ (by intro T j p q h hp; exact holds_top _)

@[simp] theorem mem_top (p : Γ ⟶ P.carrier) (e : Γ ⟶ 𝟙_ C) :
    Mem P p (e ≫ top P) := by
  rw [top, mem_encode]
  exact holds_top _

private abbrev meetFamily (P : OmegaCat ρ) :=
  Family.changeParam (family P) (fst (obj P).carrier (obj P).carrier) ⊓
    Family.changeParam (family P) (snd (obj P).carrier (obj P).carrier)

def meet : (obj P).carrier ⊗ (obj P).carrier ⟶ (obj P).carrier :=
  encode P (meetFamily P) (by
    intro T j a b h ha
    simp only [meetFamily, Family.Holds, holds_inf, holds_pull, lift_whiskerLeft] at ha ⊢
    exact ⟨upper P h ha.1, upper P h ha.2⟩)

@[simp] theorem mem_meet (p : Γ ⟶ P.carrier) (U V : Γ ⟶ (obj P).carrier) :
    Mem P p (lift U V ≫ meet P) ↔ Mem P p U ∧ Mem P p V := by
  rw [meet, mem_encode]
  simp only [meetFamily, Family.Holds, holds_inf, holds_pull, lift_whiskerLeft, lift_fst, lift_snd]

private theorem unionFamily_holds (F : Subobject ((obj P).carrier ⊗ Γ))
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (Matrix.convolve F (family P)) p j ↔ Locally Δ (fun T e =>
      ∃ U : T ⟶ (obj P).carrier, Family.Holds F U (e ≫ j) ∧ Mem P (e ≫ p) U) :=
  Matrix.holds_convolve F (family P) p j

def union (F : Subobject ((obj P).carrier ⊗ Γ)) : Γ ⟶ (obj P).carrier :=
  encode P (Matrix.convolve F (family P)) (by
    intro T j p q hpq hp
    apply (unionFamily_holds P F q j).mpr
    exact ((unionFamily_holds P F p j).mp hp).map
      (fun _ e ⟨U, hu, hU⟩ => ⟨U, hu, upper P (P.reindex e hpq) hU⟩))

theorem mem_union (F : Subobject ((obj P).carrier ⊗ Γ))
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Mem P p (j ≫ union P F) ↔ Locally Δ (fun T e =>
      ∃ U : T ⟶ (obj P).carrier, Family.Holds F U (e ≫ j) ∧ Mem P (e ≫ p) U) := by
  rw [union, mem_encode]
  exact unionFamily_holds P F p j

def join : Power (Ω := Ω) (obj P).carrier ⟶ (obj P).carrier :=
  union P (Family.universal ρ (obj P).carrier)

/-- The union is the internal join, including for families in a slice. -/
theorem union_le_iff (F : Subobject ((obj P).carrier ⊗ Γ))
    (j : Δ ⟶ Γ) (V : Δ ⟶ (obj P).carrier) :
    (obj P).relates (j ≫ union P F) V ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (U : T ⟶ (obj P).carrier),
        Family.Holds F U (e ≫ j) → (obj P).relates U (e ≫ V) := by
  constructor
  · intro h T e U hU
    apply (relates_iff ..).mpr
    intro W d x hx
    rw [← Category.assoc d e V]
    apply (relates_iff ..).mp h (d ≫ e) x
    rw [← Category.assoc, mem_union]
    exact Locally.here ⟨d ≫ U, by
      simpa only [Category.id_comp, Category.assoc] using
        And.intro (Family.reindex d hU) hx⟩
  · intro h
    apply (relates_iff ..).mpr
    intro T e x hx
    rw [← Category.assoc e, mem_union] at hx
    obtain ⟨W, d, hd, U, hU, hUx⟩ := hx
    have hk := (relates_iff ..).mp (h (d ≫ e) U (by
      simpa only [Category.assoc] using hU)) (𝟙 W) (d ≫ x)
    simp only [Category.id_comp] at hk
    exact Family.reflect d (by simpa only [Category.assoc] using hk hUx)

end EffectiveDomainTheory.Upper
