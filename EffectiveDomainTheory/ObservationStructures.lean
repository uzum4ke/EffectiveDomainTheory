import EffectiveDomainTheory.OvertFamilies
import EffectiveDomainTheory.TruthValues

/-!
# Observation structures (§4.4: Definition 4.10, Lemma 4.11, Appendix C.6)

An observation structure on an internal preorder `P` is a subobject `O ↪ Up(P)`
containing the Σ-valued constants and closed under finite meets and unions of overt
subfamilies. All clauses are stated for families in a variable context, so they hold
uniformly in parameters.

Following Appendix C.6, the clauses are also expressed by a bounded formula on the
power object `P(Up(P))`, using the internal formula `OvertΣ` of `OvertFamilies`. This
gives the object of observation structures. The observation closure `clΣ(A)` of
Lemma 4.11 is the internal intersection of all observation structures containing `A`,
formed by universal quantification over that object. Its formation commutes with
substitution of the parameter, which is the slice argument of C.6. A monotone map whose
inverse image sends generators to observations sends the whole closure to observations.

Finally, `ObservedPreorder` is the locally preordered category `OPreΣ(E)`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Upper

variable (P : OmegaCat ρ) {Q R : OmegaCat ρ}

/-- The constant upper predicate with a given truth value. -/
def constant : Ω ⟶ (obj P).carrier :=
  encode P (pull (snd P.carrier Ω) (Truth.value ρ)) (by
    intro T j p q _ hp
    simpa only [Family.Holds, holds_pull, lift_snd] using hp)

@[simp] theorem mem_constant (p : Γ ⟶ P.carrier) (t : Γ ⟶ Ω) :
    Mem P p (t ≫ constant P) ↔ Truth.Holds ρ t := by
  rw [constant, mem_encode]
  simp only [Family.Holds, holds_pull, lift_snd]

/-- Inverse image of upper predicates along a monotone map. -/
def comap {P : OmegaCat ρ} (f : P ⟶ Q) : (obj Q).carrier ⟶ (obj P).carrier :=
  encode P (pull (f.arrow ▷ (obj Q).carrier) (family Q)) (by
    intro T j p q h hp
    simp only [Family.Holds, holds_pull, lift_whiskerRight] at hp ⊢
    exact upper Q (OmegaFunctor.map_rel f h) hp)

@[simp] theorem mem_comap {P : OmegaCat ρ} (f : P ⟶ Q) (p : Γ ⟶ P.carrier)
    (V : Γ ⟶ (obj Q).carrier) : Mem P p (V ≫ comap f) ↔ Mem Q (p ≫ f.arrow) V := by
  rw [comap, mem_encode]
  simp only [Family.Holds, holds_pull, lift_whiskerRight]

@[simp] theorem comap_id : comap (𝟙 P) = 𝟙 (obj P).carrier :=
  ext P fun _ e p => by
    rw [mem_comap, Category.comp_id]
    change Mem P (p ≫ 𝟙 P.carrier) e ↔ _
    rw [Category.comp_id]

theorem comap_comp {P : OmegaCat ρ} (f : P ⟶ Q) (g : Q ⟶ R) :
    comap (f ≫ g) = comap g ≫ comap f :=
  ext P fun _ e p => by
    rw [mem_comap, ← Category.assoc, mem_comap, mem_comap, Category.assoc]
    rfl

theorem constant_comap {P : OmegaCat ρ} (f : P ⟶ Q) : constant Q ≫ comap f = constant P :=
  ext P fun _ e p => by
    rw [← Category.assoc, mem_comap, mem_constant, mem_constant]

theorem top_comap {P : OmegaCat ρ} (f : P ⟶ Q) : top Q ≫ comap f = top P :=
  ext P fun _ e p => by
    rw [← Category.assoc, mem_comap]
    exact ⟨fun _ => mem_top P p e, fun _ => mem_top Q _ e⟩

theorem meet_comap {P : OmegaCat ρ} (f : P ⟶ Q) (U V : Γ ⟶ (obj Q).carrier) :
    (lift U V ≫ meet Q) ≫ comap f = lift (U ≫ comap f) (V ≫ comap f) ≫ meet P :=
  ext P fun _ e p => by
    simp only [← Category.assoc, comp_lift, mem_comap, mem_meet]

theorem union_comap {P : OmegaCat ρ} (f : P ⟶ Q) (S : Subobject ((obj Q).carrier ⊗ Γ)) :
    union Q S ≫ comap f = union P (Family.image (comap f) S) :=
  ext P fun _ e p => by
    rw [← Category.assoc, mem_comap, mem_union, mem_union_image]
    simp only [mem_comap, Category.assoc]

/-- Unions of families are stable under substitution of the parameter. -/
theorem union_substitute (S : Subobject ((obj P).carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    g ≫ union P S = union P (Family.changeParam S g) :=
  ext P fun _ e p => by
    rw [← Category.assoc, mem_union, mem_union]
    simp only [Family.holds_changeParam, Category.assoc]

end Upper

theorem holds_family_comp {X : C} (g : Γ ⟶ Power (Ω := Ω) X) (d : Δ ⟶ Γ) {T : C}
    (a : T ⟶ X) (e : T ⟶ Δ) :
    Family.Holds (family ρ (d ≫ g)) a e ↔ Family.Holds (family ρ g) a (e ≫ d) := by
  rw [holds_family, holds_family, Category.assoc]

theorem classify_family {X : C} (g : Γ ⟶ Power (Ω := Ω) X) : classify ρ (family ρ g) = g :=
  (powerEquiv ρ X Γ).symm_apply_apply g

/-- Definition 4.10, for a family `O` of upper predicates on `P` in context `J`:
the Σ-valued constants belong to `O`, and `O` is closed under finite meets and under
unions of overt subfamilies. Every clause quantifies over further contexts. -/
structure IsObservation (σ : Subobject Ω) (P : OmegaCat ρ)
    (O : Subobject ((Upper.obj P).carrier ⊗ J)) : Prop where
  constant {T : C} (j : T ⟶ J) (s : T ⟶ (σ : C)) :
    Family.Holds O (s ≫ σ.arrow ≫ Upper.constant P) j
  top {T : C} (j : T ⟶ J) : Family.Holds O (toUnit T ≫ Upper.top P) j
  meet {T : C} (j : T ⟶ J) {U V : T ⟶ (Upper.obj P).carrier} :
    Family.Holds O U j → Family.Holds O V j → Family.Holds O (lift U V ≫ Upper.meet P) j
  union {T : C} (j : T ⟶ J) (S : Subobject ((Upper.obj P).carrier ⊗ T)) :
    (∀ ⦃T' : C⦄ (e : T' ⟶ T) (U : T' ⟶ (Upper.obj P).carrier),
      Family.Holds S U e → Family.Holds O U (e ≫ j)) →
    OvertFamily ρ σ S → Family.Holds O (Upper.union P S) j

theorem IsObservation.changeParam {P : OmegaCat ρ} {O : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h : IsObservation σ P O) (g : Γ ⟶ J) : IsObservation σ P (Family.changeParam O g) where
  constant j s := (Family.holds_changeParam ..).mpr (h.constant _ s)
  top j := (Family.holds_changeParam ..).mpr (h.top _)
  meet j _ _ hU hV := (Family.holds_changeParam ..).mpr
    (h.meet _ ((Family.holds_changeParam ..).mp hU) ((Family.holds_changeParam ..).mp hV))
  union j S hS ho := (Family.holds_changeParam ..).mpr (h.union _ S (fun _ e U hU => by
    have hU' := (Family.holds_changeParam ..).mp (hS e U hU)
    rwa [Category.assoc] at hU') ho)

theorem holds_comapFamily {P Q : OmegaCat ρ} (f : P ⟶ Q)
    (O : Subobject ((Upper.obj P).carrier ⊗ J)) (V : Γ ⟶ (Upper.obj Q).carrier) (j : Γ ⟶ J) :
    Family.Holds (pull (Upper.comap f ▷ J) O) V j ↔ Family.Holds O (V ≫ Upper.comap f) j := by
  simp only [Family.Holds, holds_pull, lift_whiskerRight]

/-- Inverse image along a monotone map carries observation structures back. -/
theorem IsObservation.comap {P Q : OmegaCat ρ} (f : P ⟶ Q)
    {O : Subobject ((Upper.obj P).carrier ⊗ J)} (h : IsObservation σ P O) :
    IsObservation σ Q (pull (Upper.comap f ▷ J) O) where
  constant j s := (holds_comapFamily ..).mpr (by
    rw [Category.assoc, Category.assoc, Upper.constant_comap]
    exact h.constant j s)
  top j := (holds_comapFamily ..).mpr (by
    rw [Category.assoc, Upper.top_comap]
    exact h.top j)
  meet j _ _ hU hV := (holds_comapFamily ..).mpr (by
    rw [Upper.meet_comap]
    exact h.meet j ((holds_comapFamily ..).mp hU) ((holds_comapFamily ..).mp hV))
  union j S hS ho := (holds_comapFamily ..).mpr (by
    rw [Upper.union_comap]
    refine h.union j _ (fun T' e U hU => ?_) (ho.image _)
    obtain ⟨W, d, hd, a, ha, hSa⟩ := (Family.holds_image ..).mp hU
    have ha' := (holds_comapFamily ..).mp (hS _ a hSa)
    rw [ha] at ha'
    exact Family.reflect d (by simpa only [Category.assoc] using ha'))

section Locus

variable (σ) (P : OmegaCat ρ)

/-- The constant clause of Definition 4.10 as a predicate on `P(Up(P))`. -/
def constantClause : Subobject (Power (Ω := Ω) (Upper.obj P).carrier) :=
  forallOn ρ (σ : C)
    (pull (lift (fst (σ : C) _ ≫ σ.arrow ≫ Upper.constant P) (snd (σ : C) _))
      (Family.universal ρ (Upper.obj P).carrier))

/-- The nullary-meet clause. -/
def topClause : Subobject (Power (Ω := Ω) (Upper.obj P).carrier) :=
  pull (lift (toUnit _ ≫ Upper.top P) (𝟙 _)) (Family.universal ρ (Upper.obj P).carrier)

/-- The binary-meet clause. -/
def meetClause : Subobject (Power (Ω := Ω) (Upper.obj P).carrier) :=
  includesOn ρ ((Upper.obj P).carrier ⊗ (Upper.obj P).carrier)
    (pull (lift (fst _ _ ≫ fst _ _) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier) ⊓
      pull (lift (fst _ _ ≫ snd _ _) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier))
    (pull (lift (fst _ _ ≫ Upper.meet P) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier))

/-- The clause for unions of overt subfamilies: for every `S ∈ P(Up(P))` with
`S ⊆ O` and `OvertΣ(S)`, the union `⋁ S` belongs to `O` (Appendix C.6). -/
def unionClause : Subobject (Power (Ω := Ω) (Upper.obj P).carrier) :=
  includesOn ρ (Power (Ω := Ω) (Upper.obj P).carrier)
    (Family.inclusionMatrix ρ (Family.universal ρ (Upper.obj P).carrier) ⊓
      pull (fst _ _) (overtLocus ρ σ (Upper.obj P).carrier))
    (pull (lift (fst _ _ ≫ Upper.join P) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier))

/-- The object of observation structures on `P`, a subobject of `P(Up(P))`. -/
def observationLocus : Subobject (Power (Ω := Ω) (Upper.obj P).carrier) :=
  constantClause σ P ⊓ topClause P ⊓ meetClause P ⊓ unionClause σ P

variable {σ P}

theorem constantClause_iff (g : J ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
    (constantClause σ P).Factors g ↔ ∀ ⦃T : C⦄ (j : T ⟶ J) (s : T ⟶ (σ : C)),
      Family.Holds (family ρ g) (s ≫ σ.arrow ≫ Upper.constant P) j := by
  rw [constantClause, holds_forallOn]
  refine forall_congr' fun T => forall_congr' fun j => forall_congr' fun s => ?_
  rw [holds_pull, holds_family]
  simp only [Family.Holds, comp_lift, lift_fst_assoc, lift_snd]

theorem topClause_iff (g : J ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
    (topClause P).Factors g ↔ ∀ ⦃T : C⦄ (j : T ⟶ J),
      Family.Holds (family ρ g) (toUnit T ≫ Upper.top P) j := by
  constructor
  · intro h T j
    have hj := holds_precomp h j
    rw [topClause, holds_pull] at hj
    rw [holds_family]
    simpa only [Family.Holds, comp_lift, Category.comp_id, comp_toUnit_assoc] using hj
  · intro h
    have hj := h (𝟙 J)
    rw [holds_family, Category.id_comp] at hj
    rw [topClause, holds_pull]
    simpa only [Family.Holds, comp_lift, Category.comp_id, comp_toUnit_assoc] using hj

theorem meetClause_iff (g : J ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
    (meetClause P).Factors g ↔ ∀ ⦃T : C⦄ (j : T ⟶ J) (U V : T ⟶ (Upper.obj P).carrier),
      Family.Holds (family ρ g) U j → Family.Holds (family ρ g) V j →
        Family.Holds (family ρ g) (lift U V ≫ Upper.meet P) j := by
  rw [meetClause, holds_includesOn]
  have unfold {T : C} (e : T ⟶ J) (a : T ⟶ (Upper.obj P).carrier ⊗ (Upper.obj P).carrier) :
      ((pull (lift (fst _ _ ≫ fst _ _) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier) ⊓
        pull (lift (fst _ _ ≫ snd _ _) (snd _ _)) (Family.universal ρ (Upper.obj P).carrier)).Factors
          (lift a (e ≫ g)) ↔
        Family.Holds (family ρ g) (a ≫ fst _ _) e ∧ Family.Holds (family ρ g) (a ≫ snd _ _) e) ∧
      ((pull (lift (fst _ _ ≫ Upper.meet P) (snd _ _))
        (Family.universal ρ (Upper.obj P).carrier)).Factors (lift a (e ≫ g)) ↔
        Family.Holds (family ρ g) (a ≫ Upper.meet P) e) := by
    rw [holds_inf, holds_pull, holds_pull, holds_pull, holds_family, holds_family, holds_family]
    simp only [Family.Holds, comp_lift, lift_fst_assoc, lift_snd, and_self]
  constructor
  · intro h T j U V hU hV
    have hm := h j (lift U V)
    rw [(unfold j _).1, (unfold j _).2, lift_fst, lift_snd] at hm
    exact hm ⟨hU, hV⟩
  · intro h T e a ha
    rw [(unfold e a).1] at ha
    rw [(unfold e a).2]
    have hm := h e _ _ ha.1 ha.2
    rwa [lift_comp_fst_snd] at hm

theorem unionClause_iff (g : J ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
    (unionClause σ P).Factors g ↔ ∀ ⦃T : C⦄ (j : T ⟶ J)
      (S : Subobject ((Upper.obj P).carrier ⊗ T)),
      (∀ ⦃T' : C⦄ (e : T' ⟶ T) (U : T' ⟶ (Upper.obj P).carrier),
        Family.Holds S U e → Family.Holds (family ρ g) U (e ≫ j)) →
      OvertFamily ρ σ S → Family.Holds (family ρ g) (Upper.union P S) j := by
  rw [unionClause, holds_includesOn]
  have unfold {T : C} (e : T ⟶ J) (s : T ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
      ((Family.inclusionMatrix ρ (Family.universal ρ (Upper.obj P).carrier) ⊓
        pull (fst _ _) (overtLocus ρ σ (Upper.obj P).carrier)).Factors (lift s (e ≫ g)) ↔
        (∀ ⦃T' : C⦄ (d : T' ⟶ T) (U : T' ⟶ (Upper.obj P).carrier),
          Family.Holds (family ρ s) U d → Family.Holds (family ρ g) U (d ≫ e)) ∧
        OvertFamily ρ σ (family ρ s)) ∧
      ((pull (lift (fst _ _ ≫ Upper.join P) (snd _ _))
        (Family.universal ρ (Upper.obj P).carrier)).Factors (lift s (e ≫ g)) ↔
        Family.Holds (family ρ g) (Upper.union P (family ρ s)) e) := by
    refine ⟨?_, ?_⟩
    · rw [holds_inf, Family.holds_inclusion, holds_pull, lift_fst, factors_overtLocus_iff]
      refine and_congr_left' (forall_congr' fun T' => forall_congr' fun d =>
        forall_congr' fun U => ?_)
      rw [holds_family, holds_family, Category.assoc]
    · rw [holds_pull, holds_family, ← Upper.union_eq_join, classify_family]
      simp only [Family.Holds, comp_lift, lift_fst_assoc, lift_snd]
  constructor
  · intro h T j S hS ho
    have hm := h j (classify ρ S)
    rw [(unfold j _).1, (unfold j _).2, family_classify] at hm
    exact hm ⟨hS, ho⟩
  · intro h T e s hs
    rw [(unfold e s).1] at hs
    rw [(unfold e s).2]
    exact h e _ hs.1 hs.2

/-- Appendix C.6: the generalized elements of the object of observation structures are
exactly the observation structures in context. -/
theorem factors_observationLocus_iff (g : J ⟶ Power (Ω := Ω) (Upper.obj P).carrier) :
    (observationLocus σ P).Factors g ↔ IsObservation σ P (family ρ g) := by
  rw [observationLocus, holds_inf, holds_inf, holds_inf, constantClause_iff, topClause_iff,
    meetClause_iff, unionClause_iff]
  constructor
  · rintro ⟨⟨⟨hc, ht⟩, hm⟩, hu⟩
    exact ⟨fun j s => hc j s, fun j => ht j, fun j _ _ hU hV => hm j _ _ hU hV,
      fun j S hS ho => hu j S hS ho⟩
  · intro h
    exact ⟨⟨⟨fun _ j s => h.constant j s, fun _ j => h.top j⟩,
      fun _ j _ _ hU hV => h.meet j hU hV⟩, fun _ j S hS ho => h.union j S hS ho⟩

theorem classify_observationLocus_iff (O : Subobject ((Upper.obj P).carrier ⊗ J)) :
    (observationLocus σ P).Factors (classify ρ O) ↔ IsObservation σ P O := by
  rw [factors_observationLocus_iff, family_classify]

end Locus

section Closure

variable (σ) (P : OmegaCat ρ)

/-- Lemma 4.11: the observation closure of a family `A₀` in context `J`. A predicate
`U` belongs to it when it belongs to every observation structure containing `A₀`; the
quantifier ranges over the object of observation structures. -/
def closure (A₀ : Subobject ((Upper.obj P).carrier ⊗ J)) :
    Subobject ((Upper.obj P).carrier ⊗ J) :=
  includesOn ρ (Power (Ω := Ω) (Upper.obj P).carrier)
    (pull (fst _ _) (observationLocus σ P) ⊓
      includesOn ρ (Upper.obj P).carrier
        (pull ((Upper.obj P).carrier ◁ (snd _ _ ≫ snd _ _)) A₀)
        (pull ((Upper.obj P).carrier ◁ fst _ _) (Family.universal ρ (Upper.obj P).carrier)))
    (pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) (Family.universal ρ (Upper.obj P).carrier))

variable {σ P}

theorem holds_closure (A₀ : Subobject ((Upper.obj P).carrier ⊗ J))
    (U : Γ ⟶ (Upper.obj P).carrier) (j : Γ ⟶ J) :
    Family.Holds (closure σ P A₀) U j ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (O : T ⟶ Power (Ω := Ω) (Upper.obj P).carrier),
        (observationLocus σ P).Factors O →
        (∀ ⦃T' : C⦄ (d : T' ⟶ T) (a : T' ⟶ (Upper.obj P).carrier),
          Family.Holds A₀ a (d ≫ e ≫ j) → Family.Holds (family ρ O) a d) →
        Family.Holds (family ρ O) (e ≫ U) (𝟙 T) := by
  change (closure σ P A₀).Factors (lift U j) ↔ _
  rw [closure, holds_includesOn]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun O => ?_
  rw [holds_inf, holds_pull, lift_fst, holds_pull, holds_family, Category.id_comp, and_imp]
  have hsub : (∀ ⦃T' : C⦄ (d : T' ⟶ T) (a : T' ⟶ (Upper.obj P).carrier),
      (pull ((Upper.obj P).carrier ◁ (snd _ _ ≫ snd _ _)) A₀).Factors
        (lift a (d ≫ lift O (e ≫ lift U j))) →
      (pull ((Upper.obj P).carrier ◁ fst _ _) (Family.universal ρ (Upper.obj P).carrier)).Factors
        (lift a (d ≫ lift O (e ≫ lift U j)))) ↔
      (∀ ⦃T' : C⦄ (d : T' ⟶ T) (a : T' ⟶ (Upper.obj P).carrier),
        Family.Holds A₀ a (d ≫ e ≫ j) → Family.Holds (family ρ O) a d) := by
    refine forall_congr' fun T' => forall_congr' fun d => forall_congr' fun a => ?_
    rw [holds_pull, holds_pull, lift_whiskerLeft, lift_whiskerLeft, holds_family]
    simp only [Family.Holds, Category.assoc, lift_snd_assoc, lift_fst, lift_snd]
  rw [holds_includesOn, hsub]
  simp only [Family.Holds, comp_lift, lift_snd_assoc, lift_fst]

theorem subset_closure {A₀ : Subobject ((Upper.obj P).carrier ⊗ J)}
    {U : Γ ⟶ (Upper.obj P).carrier} {j : Γ ⟶ J} (h : Family.Holds A₀ U j) :
    Family.Holds (closure σ P A₀) U j := by
  rw [holds_closure]
  intro T e O _ hsub
  exact hsub (𝟙 T) (e ≫ U) (by simpa only [Category.id_comp] using Family.reindex e h)

theorem closure_isObservation (A₀ : Subobject ((Upper.obj P).carrier ⊗ J)) :
    IsObservation σ P (closure σ P A₀) where
  constant j s := by
    rw [holds_closure]
    intro T e O hO _
    simpa only [Category.assoc] using
      ((factors_observationLocus_iff O).mp hO).constant (𝟙 T) (e ≫ s)
  top j := by
    rw [holds_closure]
    intro T e O hO _
    simpa only [comp_toUnit_assoc] using ((factors_observationLocus_iff O).mp hO).top (𝟙 T)
  meet j U V hU hV := by
    rw [holds_closure] at hU hV ⊢
    intro T e O hO hsub
    simpa only [comp_lift_assoc] using
      ((factors_observationLocus_iff O).mp hO).meet (𝟙 T) (hU e O hO hsub) (hV e O hO hsub)
  union j S hS ho := by
    rw [holds_closure]
    intro T e O hO hsub
    rw [Upper.union_substitute]
    refine ((factors_observationLocus_iff O).mp hO).union (𝟙 T) _ (fun T' d U hU => ?_)
      (ho.changeParam e)
    rw [Family.holds_changeParam] at hU
    have hU' := (holds_closure ..).mp (hS _ U hU) (𝟙 T') (d ≫ O) (holds_precomp hO d)
      (fun T'' d' a ha => by
        rw [holds_family_comp]
        exact hsub _ a (by simpa only [Category.id_comp, Category.assoc] using ha))
    rw [holds_family_comp] at hU'
    simpa only [Category.id_comp, Category.comp_id] using hU'

/-- Minimality of the closure (Lemma 4.11). -/
theorem closure_le {A₀ O : Subobject ((Upper.obj P).carrier ⊗ J)} (hO : IsObservation σ P O)
    (h : ∀ ⦃T : C⦄ (U : T ⟶ (Upper.obj P).carrier) (j : T ⟶ J),
      Family.Holds A₀ U j → Family.Holds O U j)
    {U : Γ ⟶ (Upper.obj P).carrier} {j : Γ ⟶ J} (hU : Family.Holds (closure σ P A₀) U j) :
    Family.Holds O U j := by
  have hc := (holds_closure ..).mp hU (𝟙 Γ) (j ≫ classify ρ O)
    (holds_precomp ((classify_observationLocus_iff O).mpr hO) j)
    (fun T d a ha => by
      rw [holds_family_comp, family_classify]
      exact h a _ (by simpa only [Category.id_comp] using ha))
  rw [holds_family_comp, family_classify] at hc
  simpa only [Category.id_comp] using hc

/-- The closure is formed uniformly in the parameter: substitution commutes with it.
This is the slice argument of Appendix C.6. -/
theorem closure_substitute (A₀ : Subobject ((Upper.obj P).carrier ⊗ J)) (g : Γ ⟶ J) :
    Family.changeParam (closure σ P A₀) g = closure σ P (Family.changeParam A₀ g) := by
  apply Matrix.eq_of_pairs
  intro T U k
  change Family.Holds (Family.changeParam (closure σ P A₀) g) U k ↔
    Family.Holds (closure σ P (Family.changeParam A₀ g)) U k
  rw [Family.holds_changeParam, holds_closure, holds_closure]
  simp only [Family.holds_changeParam, Category.assoc]

/-- Lemma 4.11: inverse image commutes with the tests for membership in an observation
structure. A monotone map whose inverse image sends the generators into an observation
structure sends the whole closure there. -/
theorem comap_closure {P Q : OmegaCat ρ} (f : P ⟶ Q)
    {A₀ : Subobject ((Upper.obj Q).carrier ⊗ J)} {O : Subobject ((Upper.obj P).carrier ⊗ J)}
    (hO : IsObservation σ P O)
    (h : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj Q).carrier) (j : T ⟶ J),
      Family.Holds A₀ V j → Family.Holds O (V ≫ Upper.comap f) j)
    {V : Γ ⟶ (Upper.obj Q).carrier} {j : Γ ⟶ J} (hV : Family.Holds (closure σ Q A₀) V j) :
    Family.Holds O (V ≫ Upper.comap f) j :=
  (holds_comapFamily ..).mp (closure_le (hO.comap f)
    (fun _ V j hV => (holds_comapFamily ..).mpr (h V j hV)) hV)

end Closure

section Global

/-- A subobject regarded as a family over the terminal context. -/
abbrev globalFamily {A : C} (O : Subobject A) : Subobject (A ⊗ 𝟙_ C) :=
  pull (fst A (𝟙_ C)) O

omit [MonoidalClosed C] in
@[simp] theorem holds_globalFamily {A : C} (O : Subobject A) (a : Γ ⟶ A) (j : Γ ⟶ 𝟙_ C) :
    Family.Holds (globalFamily O) a j ↔ O.Factors a := by
  simp only [Family.Holds, holds_pull, lift_fst]

variable (σ) (P : OmegaCat ρ)

/-- Definition 4.10: an observation structure on `P`. -/
abbrev IsObservationStructure (O : Subobject (Upper.obj P).carrier) : Prop :=
  IsObservation σ P (globalFamily O)

/-- The observation structure `clΣ(G)` generated by `G` (Lemma 4.11). -/
def generated (G : Subobject (Upper.obj P).carrier) : Subobject (Upper.obj P).carrier :=
  pull (lift (𝟙 _) (toUnit _)) (closure σ P (globalFamily G))

variable {σ P}

theorem globalFamily_generated (G : Subobject (Upper.obj P).carrier) :
    globalFamily (generated σ P G) = closure σ P (globalFamily G) := by
  apply Matrix.eq_of_pairs
  intro T U j
  change Family.Holds (globalFamily _) U j ↔ Family.Holds _ U j
  rw [holds_globalFamily, generated, holds_pull, comp_lift, Category.comp_id,
    CartesianMonoidalCategory.toUnit_unique (U ≫ toUnit _) j]

theorem generated_isObservation (G : Subobject (Upper.obj P).carrier) :
    IsObservationStructure σ P (generated σ P G) := by
  rw [IsObservationStructure, globalFamily_generated]
  exact closure_isObservation _

theorem le_generated (G : Subobject (Upper.obj P).carrier) : G ≤ generated σ P G := by
  apply le_iff_holds.mpr
  intro T U hU
  have h := subset_closure (σ := σ) (P := P) (A₀ := globalFamily G) (j := toUnit T)
    ((holds_globalFamily ..).mpr hU)
  rw [← globalFamily_generated, holds_globalFamily] at h
  exact h

theorem generated_le {G O : Subobject (Upper.obj P).carrier}
    (hO : IsObservationStructure σ P O) (h : G ≤ O) : generated σ P G ≤ O := by
  apply le_iff_holds.mpr
  intro T U hU
  have hU' : Family.Holds (closure σ P (globalFamily G)) U (toUnit T) := by
    rw [← globalFamily_generated, holds_globalFamily]
    exact hU
  have hO' := closure_le hO (fun _ V j hV => (holds_globalFamily ..).mpr
    (Subobject.factors_of_le _ h ((holds_globalFamily ..).mp hV))) hU'
  exact (holds_globalFamily ..).mp hO'

end Global

/-- An observed preorder `(P, O_P)`: an internal preorder with an observation structure. -/
structure ObservedPreorder (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  carrier : OmegaCat ρ
  obs : Subobject (Upper.obj carrier).carrier
  isObservation : IsObservationStructure σ carrier obs

namespace ObservedPreorder

/-- A map of observed preorders: a monotone map whose inverse image restricts to the
specified observations. -/
@[ext] structure Hom (X Y : ObservedPreorder ρ σ) where
  map : X.carrier ⟶ Y.carrier
  preserves : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj Y.carrier).carrier),
    Y.obs.Factors V → X.obs.Factors (V ≫ Upper.comap map)

/-- The locally preordered category `OPreΣ(E)`. -/
instance : Category (ObservedPreorder ρ σ) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ V hV => by rwa [Upper.comap_id, Category.comp_id]⟩
  comp f g := ⟨f.map ≫ g.map, fun _ V hV => by
    rw [Upper.comap_comp, ← Category.assoc]
    exact f.preserves _ (g.preserves V hV)⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

@[ext] theorem hom_ext {X Y : ObservedPreorder ρ σ} {f g : X ⟶ Y} (h : f.map = g.map) :
    f = g :=
  Hom.ext h

@[simp] theorem id_map (X : ObservedPreorder ρ σ) : (𝟙 X : X ⟶ X).map = 𝟙 X.carrier := rfl

@[simp] theorem comp_map {X Y Z : ObservedPreorder ρ σ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map := rfl

instance homPreorder (X Y : ObservedPreorder ρ σ) : Preorder (X ⟶ Y) where
  le f g := f.map ≤ g.map
  le_refl f := le_refl f.map
  le_trans _ _ _ h k := le_trans h k

/-- The forgetful functor to internal preorders. It is faithful. -/
@[simps] def forget : ObservedPreorder ρ σ ⥤ OmegaCat ρ where
  obj X := X.carrier
  map f := f.map

theorem forget_faithful {X Y : ObservedPreorder ρ σ} {f g : X ⟶ Y}
    (h : forget.map f = forget.map g) : f = g :=
  hom_ext h

/-- The observed preorder generated by a family of upper predicates. -/
def ofGenerators (P : OmegaCat ρ) (G : Subobject (Upper.obj P).carrier) :
    ObservedPreorder ρ σ :=
  ⟨P, generated σ P G, generated_isObservation G⟩

/-- Lemma 4.11: a monotone map whose inverse image sends generators to observations is
a map of observed preorders. -/
def homOfGenerators (X : ObservedPreorder ρ σ) {P : OmegaCat ρ}
    (G : Subobject (Upper.obj P).carrier) (f : X.carrier ⟶ P)
    (hf : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj P).carrier), G.Factors V →
      X.obs.Factors (V ≫ Upper.comap f)) :
    X ⟶ ofGenerators (σ := σ) P G :=
  ⟨f, fun T V hV => by
    have hV' : Family.Holds (closure σ P (globalFamily G)) V (toUnit T) := by
      rw [← globalFamily_generated]
      exact (holds_globalFamily _ _ _).mpr hV
    exact (holds_globalFamily ..).mp (comap_closure f X.isObservation
      (fun _ W j hW => (holds_globalFamily ..).mpr (hf W ((holds_globalFamily ..).mp hW))) hV')⟩

end ObservedPreorder

end EffectiveDomainTheory
