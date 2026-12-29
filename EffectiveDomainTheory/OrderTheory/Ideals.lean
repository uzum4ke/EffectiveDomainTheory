import EffectiveDomainTheory.OrderTheory.Presheaves

/-!
# The represented object of inhabited directed Ω-weights

An ideal is an inhabited, directed lower presheaf. The object of ideals is
the subobject of the power object cut out by these internal conditions, with
Ω-valued inclusion as hom. Joins and directedness use local witnesses.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω}

variable (P : OmegaCat ρ)

private def commonUpper (F : Subobject (P.carrier ⊗ J)) :
    Subobject ((P.carrier ⊗ P.carrier) ⊗ J) :=
  let A := P.carrier
  let z := fst A ((A ⊗ A) ⊗ J)
  let pair := snd A ((A ⊗ A) ⊗ J)
  let ab := pair ≫ fst (A ⊗ A) J
  let j := pair ≫ snd (A ⊗ A) J
  existsOn A (pull (lift z j) F ⊓
    (pull (lift (ab ≫ fst A A) z) P.matrix ⊓ pull (lift (ab ≫ snd A A) z) P.matrix))

private theorem holds_commonUpper (F : Subobject (P.carrier ⊗ J))
    (a b : Γ ⟶ P.carrier) (j : Γ ⟶ J) :
    (commonUpper P F).Factors (lift (lift a b) j) ↔ Locally Γ (fun T e =>
      ∃ z : T ⟶ P.carrier, Family.Holds F z (e ≫ j) ∧
        P.relates (e ≫ a) z ∧ P.relates (e ≫ b) z) := by
  unfold commonUpper
  rw [holds_existsOn]
  simp only [Family.Holds, OmegaCat.relates, holds_inf, holds_pull, comp_lift, Category.assoc,
    lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc]

def directedCondition (F : Subobject (P.carrier ⊗ J)) : Subobject J :=
  let A := P.carrier
  let ab := fst (A ⊗ A) J
  let j := snd (A ⊗ A) J
  includesOn ρ (A ⊗ A) (pull (lift (ab ≫ fst A A) j) F ⊓ pull (lift (ab ≫ snd A A) j) F)
    (commonUpper P F)

theorem holds_directed (F : Subobject (P.carrier ⊗ J)) (j : Γ ⟶ J) :
    (directedCondition P F).Factors j ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a b : T ⟶ P.carrier),
      Family.Holds F a (e ≫ j) → Family.Holds F b (e ≫ j) → Locally T (fun V d =>
        ∃ z : V ⟶ P.carrier, Family.Holds F z (d ≫ e ≫ j) ∧
          P.relates (d ≫ a) z ∧ P.relates (d ≫ b) z) := by
  unfold directedCondition
  rw [holds_includesOn]
  constructor
  · intro h T e a b ha hb
    apply (holds_commonUpper P F a b (e ≫ j)).mp
    apply h e (lift a b)
    simpa only [holds_inf, holds_pull, comp_lift, Category.assoc, lift_fst, lift_snd,
      lift_fst_assoc, lift_snd_assoc] using And.intro ha hb
  · intro h T e ab hab
    simp only [holds_inf, holds_pull, comp_lift, lift_fst_assoc, lift_snd, Category.assoc] at hab
    have hPair := lift_comp_fst_snd ab
    rw [← hPair]
    exact (holds_commonUpper ..).mpr (h e _ _ hab.1 hab.2)

/-- A test-context characterization of the ideal locus. -/
structure IsIdeal (F : Subobject (P.carrier ⊗ J)) : Prop where
  lower {T : C} (j : T ⟶ J) {a b : T ⟶ P.carrier} :
    P.relates a b → Family.Holds F b j → Family.Holds F a j
  inhabited {T : C} (j : T ⟶ J) :
    Locally T (fun V e => ∃ a : V ⟶ P.carrier, Family.Holds F a (e ≫ j))
  directed {T : C} (j : T ⟶ J) {a b : T ⟶ P.carrier} :
    Family.Holds F a j → Family.Holds F b j →
      Locally T (fun V e => ∃ z : V ⟶ P.carrier, Family.Holds F z (e ≫ j) ∧
        P.relates (e ≫ a) z ∧ P.relates (e ≫ b) z)

abbrev locus : Subobject (Power (Ω := Ω) P.carrier) :=
  Presheaf.lowerLocus P ⊓
    (existsOn P.carrier (Family.universal ρ P.carrier) ⊓
      directedCondition P (Family.universal ρ P.carrier))

abbrev family := Family.restrict ρ (locus P)

/-- The Ω-category of ideals, with its actual internal carrier. -/
abbrev obj : OmegaCat ρ := Family.inclusionCategory ρ (family P)

abbrev Mem (a : Γ ⟶ P.carrier) (I : Γ ⟶ (obj P).carrier) := Family.Holds (family P) a I

theorem relates_iff (I K : Γ ⟶ (obj P).carrier) :
    (obj P).relates I K ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ P.carrier),
      Mem P a (e ≫ I) → Mem P a (e ≫ K) :=
  Family.inclusion_relates _ I K

theorem separated : (obj P).IsSeparated := Family.restrict_separated (locus P)

theorem classify_iff (F : Subobject (P.carrier ⊗ Γ)) :
    (locus P).Factors (classify ρ F) ↔ IsIdeal P F := by
  have hF {T : C} (x : T ⟶ P.carrier) (j : T ⟶ Γ) :
      Family.Holds (Family.universal ρ P.carrier) x (j ≫ classify ρ F) ↔
        Family.Holds F x j := by
    rw [← Family.holds_changeParam, Family.universal_classify]
  rw [locus, holds_inf, holds_inf, Presheaf.lower_classify_iff,
    holds_existsOn, holds_directed]
  change (_ ∧ Locally Γ (fun T e => ∃ a : T ⟶ P.carrier,
    Family.Holds (Family.universal ρ P.carrier) a (e ≫ classify ρ F)) ∧ _) ↔ _
  simp only [← Category.assoc, hF]
  constructor
  · rintro ⟨hl, hi, hd⟩
    constructor
    · intro T j a b
      exact hl j a b
    · intro T j
      have test := (holds_existsOn F (𝟙 Γ)).mpr
        (hi.map fun _ e ⟨x, hx⟩ => ⟨x, by simpa only [Category.comp_id] using hx⟩)
      exact (holds_existsOn F j).mp (by
        simpa only [Category.comp_id] using holds_precomp test j)
    · intro T j a b
      exact hd j a b
  · intro h
    refine ⟨fun _ j _ _ => h.lower j, ?_, ?_⟩
    · exact (h.inhabited (𝟙 Γ)).map fun _ _ ⟨a, ha⟩ =>
        ⟨a, by simpa only [Category.comp_id] using ha⟩
    · intro T j a b
      exact h.directed j

def encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsIdeal P F) : Γ ⟶ (obj P).carrier :=
  Family.encode (locus P) F ((classify_iff P F).mpr h)

@[simp] theorem mem_encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsIdeal P F)
    (a : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) :
    Mem P a (e ≫ encode P F h) ↔ Family.Holds F a e := by
  change Family.Holds (family P) a (e ≫ encode P F h) ↔ _
  rw [← Family.holds_changeParam, encode, Family.restrict_encode]

theorem isIdeal (I : Γ ⟶ (obj P).carrier) : IsIdeal P (Family.changeParam (family P) I) := by
  apply (classify_iff P _).mp
  rw [Family.restrict_classify]
  exact Subobject.factors_comp_arrow I

theorem lower {I : Γ ⟶ (obj P).carrier} {a b : Γ ⟶ P.carrier}
    (h : P.relates a b) (hb : Mem P b I) : Mem P a I := by
  have ha := (isIdeal P I).lower (𝟙 Γ) h (by
    simpa only [Family.holds_changeParam, Category.id_comp] using hb)
  simpa only [Family.holds_changeParam, Category.id_comp] using ha

theorem inhabited (I : Γ ⟶ (obj P).carrier) :
    Locally Γ (fun T e => ∃ a : T ⟶ P.carrier, Mem P a (e ≫ I)) := by
  simpa only [Family.holds_changeParam, Category.comp_id] using (isIdeal P I).inhabited (𝟙 Γ)

theorem directed {I : Γ ⟶ (obj P).carrier} {a b : Γ ⟶ P.carrier}
    (ha : Mem P a I) (hb : Mem P b I) : Locally Γ (fun T e =>
      ∃ z : T ⟶ P.carrier, Mem P z (e ≫ I) ∧ P.relates (e ≫ a) z ∧ P.relates (e ≫ b) z) := by
  have h := (isIdeal P I).directed (𝟙 Γ) (a := a) (b := b)
  simp only [Family.holds_changeParam, Category.comp_id, Category.id_comp] at h
  exact h ha hb

theorem mem_reindex {I : Γ ⟶ (obj P).carrier} {a : Γ ⟶ P.carrier}
    (h : Mem P a I) (e : Δ ⟶ Γ) : Mem P (e ≫ a) (e ≫ I) :=
  Family.reindex e h

theorem mem_reflect {I : Γ ⟶ (obj P).carrier} {a : Γ ⟶ P.carrier}
    (e : Δ ⟶ Γ) [IsRegularEpi e] (h : Mem P (e ≫ a) (e ≫ I)) : Mem P a I :=
  Family.reflect e h

theorem ext {I K : Γ ⟶ (obj P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ P.carrier), Mem P a (e ≫ I) ↔ Mem P a (e ≫ K)) :
    I = K := separated P ((relates_iff ..).mpr fun _ e a => (h e a).mp)
      ((relates_iff ..).mpr fun _ e a => (h e a).mpr)

theorem principal_isIdeal : IsIdeal P P.matrix where
  lower := by intro T j a b h h'; exact P.trans h h'
  inhabited := by
    intro T j
    exact Locally.here ⟨j, by simpa only [Category.id_comp] using P.refl j⟩
  directed := by
    intro T j a b ha hb
    exact Locally.here ⟨j, by
      simpa only [Category.id_comp] using And.intro (P.refl j) (And.intro ha hb)⟩

def yoneda : OmegaFunctor P (obj P) :=
  OmegaFunctor.ofArrow (encode P P.matrix (principal_isIdeal P)) (by
    intro T x y h
    apply (relates_iff ..).mpr
    intro V e a ha
    simp only [← Category.assoc e, mem_encode] at ha ⊢
    exact P.trans ha (P.reindex e h))

@[simp] theorem mem_yoneda (x y : Γ ⟶ P.carrier) :
    Mem P x (y ≫ (yoneda P).arrow) ↔ P.relates x y :=
  mem_encode P P.matrix (principal_isIdeal P) x y

/-- Yoneda on lower weights, with the enriched hom as a predicate in context. -/
theorem yoneda_relates (a : Γ ⟶ P.carrier) (I : Γ ⟶ (obj P).carrier) :
    (obj P).relates (a ≫ (yoneda P).arrow) I ↔ Mem P a I := by
  constructor
  · intro h
    simpa only [Category.id_comp] using
      (relates_iff ..).mp h (𝟙 Γ) a (by simp only [Category.id_comp, mem_yoneda]; exact P.refl a)
  · intro h
    apply (relates_iff ..).mpr
    intro T e b hb
    rw [← Category.assoc, mem_yoneda] at hb
    exact lower P hb (mem_reindex P h e)

theorem yoneda_fullyFaithful (a b : Γ ⟶ P.carrier) :
    (obj P).relates (a ≫ (yoneda P).arrow) (b ≫ (yoneda P).arrow) ↔ P.relates a b :=
  (yoneda_relates ..).trans (mem_yoneda ..)

end EffectiveDomainTheory.Ideal
