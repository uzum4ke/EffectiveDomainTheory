import EffectiveDomainTheory.OrderTheory.IdealCompletion
import EffectiveDomainTheory.OrderTheory.UpperPredicates

/-!
# The flat pairing of a lower weight with an upper presheaf (§§7–8)

The value is the convolution of the two presheaf variances. Directedness
is precisely what combines two local hits into one for a binary meet.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω}
variable (P : OmegaCat ρ)

abbrev pairMatrix (F : Subobject (P.carrier ⊗ J)) : Subobject (J ⊗ (Upper.obj P).carrier) :=
  existsOn P.carrier
    (Family.changeParam F (fst J (Upper.obj P).carrier) ⊓
      Family.changeParam (Upper.family P) (snd J (Upper.obj P).carrier))

abbrev Pairs (F : Subobject (P.carrier ⊗ J))
    (j : Γ ⟶ J) (U : Γ ⟶ (Upper.obj P).carrier) :=
  Family.Holds (pairMatrix P F) j U

private abbrev upperMatrix : Subobject ((Upper.obj P).carrier ⊗ P.carrier) :=
  pull (lift (snd (Upper.obj P).carrier P.carrier) (fst (Upper.obj P).carrier P.carrier))
    (Upper.family P)

private theorem upperMatrix_holds (U : Γ ⟶ (Upper.obj P).carrier) (p : Γ ⟶ P.carrier) :
    (upperMatrix P).Factors (lift U p) ↔ Upper.Mem P p U := by
  simp only [upperMatrix, holds_pull, comp_lift, lift_snd, lift_fst]

/-- Upper membership, with the parameter ordered oppositely so that the
target action of the distributor is lower. -/
def upperMembership : Distributor P (Upper.obj P).opposite where
  relation := upperMatrix P
  action := by
    intro T U' U p p' hU hp hpp'
    apply (upperMatrix_holds ..).mpr
    have hh := (Upper.relates_iff ..).mp ((OmegaCat.opposite_relates ..).mp hU) (𝟙 T) p
    simp only [Category.id_comp] at hh
    exact Upper.upper P hpp' (hh ((upperMatrix_holds ..).mp hp))

private abbrev pairingDistributor := (membership P).comp (upperMembership P)

def pairArrow : (obj P).carrier ⊗ (Upper.obj P).carrier ⟶ Ω :=
  ρ.homEquiv.symm (pull (lift (snd (obj P).carrier (Upper.obj P).carrier)
    (fst (obj P).carrier (Upper.obj P).carrier)) (pairingDistributor P).relation)

theorem pairs_iff (F : Subobject (P.carrier ⊗ J))
    (j : Γ ⟶ J) (U : Γ ⟶ (Upper.obj P).carrier) :
    Pairs P F j U ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Family.Holds F p (e ≫ j) ∧ Upper.Mem P p (e ≫ U)) := by
  change (existsOn P.carrier _).Factors (lift j U) ↔ _
  rw [holds_existsOn]
  simp only [holds_inf, holds_pull, Family.changeParam, lift_whiskerLeft,
    comp_lift, lift_fst, lift_snd]

theorem pairs_convolution (I : Γ ⟶ (obj P).carrier) (U : Γ ⟶ (Upper.obj P).carrier) :
    Pairs P (family P) I U ↔ (pairingDistributor P).Holds U I := by
  rw [pairs_iff, Distributor.comp_holds]
  simp only [Distributor.Holds, membership, upperMembership, upperMatrix_holds, Family.Holds]

theorem pairArrow_matrix : ρ.homEquiv (pairArrow P) = pairMatrix P (family P) := by
  unfold pairArrow
  rw [Equiv.apply_symm_apply]
  apply Matrix.eq_of_pairs
  intro T I U
  rw [holds_pull, comp_lift, lift_fst, lift_snd]
  exact (pairs_convolution P I U).symm

theorem pairs_intro {F : Subobject (P.carrier ⊗ J)}
    {j : Γ ⟶ J} {U : Γ ⟶ (Upper.obj P).carrier} {p : Γ ⟶ P.carrier}
    (hp : Family.Holds F p j) (hU : Upper.Mem P p U) : Pairs P F j U :=
  (pairs_iff ..).mpr (Locally.here ⟨p, by simpa only [Category.id_comp] using And.intro hp hU⟩)

theorem pairs_union (F : Subobject (P.carrier ⊗ J))
    (A : Subobject ((Upper.obj P).carrier ⊗ Γ)) (j : Δ ⟶ J) (g : Δ ⟶ Γ) :
    Pairs P F j (g ≫ Upper.union P A) ↔ Locally Δ (fun T e =>
      ∃ U : T ⟶ (Upper.obj P).carrier, Family.Holds A U (e ≫ g) ∧ Pairs P F (e ≫ j) U) := by
  constructor
  · intro h
    obtain ⟨T, e, he, p, hp, hU⟩ := (pairs_iff ..).mp h
    rw [← Category.assoc, Upper.mem_union] at hU
    obtain ⟨V, d, hd, U, hAU, hUp⟩ := hU
    exact ⟨V, d ≫ e, inferInstance, U, by simpa only [Category.assoc] using hAU,
      pairs_intro P (by simpa only [Category.assoc] using Family.reindex d hp)
        (by simpa only [Category.assoc] using hUp)⟩
  · intro h
    obtain ⟨T, e, he, U, hAU, hFU⟩ := h
    obtain ⟨V, d, hd, p, hp, hUp⟩ := (pairs_iff ..).mp hFU
    apply (pairs_iff ..).mpr
    refine ⟨V, d ≫ e, inferInstance, p, by simpa only [Category.assoc] using hp, ?_⟩
    rw [← Category.assoc, Upper.mem_union]
    exact Locally.here ⟨d ≫ U, by
      simpa only [Category.id_comp, Category.assoc] using And.intro (Family.reindex d hAU) hUp⟩

theorem pairs_top_iff (F : Subobject (P.carrier ⊗ J)) (j : Γ ⟶ J) :
    Pairs P F j (toUnit Γ ≫ Upper.top P) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Family.Holds F p (e ≫ j)) := by
  rw [pairs_iff]
  constructor
  · intro h
    exact h.map fun _ _ ⟨p, hp, _⟩ => ⟨p, hp⟩
  · intro h
    exact h.map fun _ e ⟨p, hp⟩ =>
      ⟨p, hp, by simpa only [Category.assoc] using Upper.mem_top P p (e ≫ toUnit Γ)⟩

theorem pairs_meet_of_ideal {F : Subobject (P.carrier ⊗ J)} (hF : IsIdeal P F)
    (j : Γ ⟶ J) (U V : Γ ⟶ (Upper.obj P).carrier) :
    Pairs P F j (lift U V ≫ Upper.meet P) ↔ Pairs P F j U ∧ Pairs P F j V := by
  constructor
  · intro h
    have hh := (pairs_iff ..).mp h
    have hh' := hh.map (fun T e ⟨p, hp, hm⟩ => ⟨p, hp, by
      simpa only [← Category.assoc e, comp_lift, Upper.mem_meet] using hm⟩ :
      ∀ ⦃T : C⦄ (e : T ⟶ Γ), (∃ p : T ⟶ P.carrier,
        Family.Holds F p (e ≫ j) ∧ Upper.Mem P p (e ≫ lift U V ≫ Upper.meet P)) →
        ∃ p : T ⟶ P.carrier, Family.Holds F p (e ≫ j) ∧
          Upper.Mem P p (e ≫ U) ∧ Upper.Mem P p (e ≫ V))
    exact ⟨(pairs_iff ..).mpr (hh'.map fun _ _ ⟨p, hp, hu, _⟩ => ⟨p, hp, hu⟩),
      (pairs_iff ..).mpr (hh'.map fun _ _ ⟨p, hp, _, hv⟩ => ⟨p, hp, hv⟩)⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨T, e, he, p, hp, hpu⟩ := (pairs_iff ..).mp hu
    obtain ⟨W, d, hd, q, hq, hqv⟩ := (pairs_iff ..).mp (Family.reindex e hv)
    obtain ⟨Z, k, hk, r, hr, hpr, hqr⟩ := hF.directed (d ≫ e ≫ j) (Family.reindex d hp) hq
    let : IsRegularEpi (k ≫ d) := inferInstance
    apply (pairs_iff ..).mpr
    refine ⟨Z, (k ≫ d) ≫ e, inferInstance, r, by simpa only [Category.assoc] using hr, ?_⟩
    rw [← Category.assoc, comp_lift, Upper.mem_meet]
    exact ⟨Upper.upper P (by simpa only [Category.assoc] using hpr)
        (by simpa only [Category.assoc] using Family.reindex k (Family.reindex d hpu)),
      Upper.upper P hqr (by simpa only [Category.assoc] using Family.reindex k hqv)⟩

/-- Flatness means preservation of the nullary and binary meets under the
represented pairing, in every context. -/
structure IsFlat (F : Subobject (P.carrier ⊗ J)) : Prop where
  top {T : C} (j : T ⟶ J) : Pairs P F j (toUnit T ≫ Upper.top P)
  meet {T : C} (j : T ⟶ J) (U V : T ⟶ (Upper.obj P).carrier) :
    Pairs P F j (lift U V ≫ Upper.meet P) ↔ Pairs P F j U ∧ Pairs P F j V

theorem flat_of_ideal {F : Subobject (P.carrier ⊗ J)} (h : IsIdeal P F) : IsFlat P F where
  top j := (pairs_top_iff ..).mpr (h.inhabited j)
  meet j U V := pairs_meet_of_ideal P h j U V

/-- The two principal upper presheaves test directedness. -/
theorem ideal_of_flat {F : Subobject (P.carrier ⊗ J)} (h : IsFlat P F)
    (lower : ∀ ⦃T : C⦄ (j : T ⟶ J) {a b : T ⟶ P.carrier},
      P.relates a b → Family.Holds F b j → Family.Holds F a j) : IsIdeal P F where
  lower := by intro T j a b; exact lower j
  inhabited j := (pairs_top_iff ..).mp (h.top j)
  directed := by
    intro T j a b ha hb
    have ha' := pairs_intro P ha ((Upper.mem_principal ..).mpr (P.refl a))
    have hb' := pairs_intro P hb ((Upper.mem_principal ..).mpr (P.refl b))
    have hj := (h.meet j _ _).mpr ⟨ha', hb'⟩
    exact ((pairs_iff ..).mp hj).map fun _ e ⟨p, hp, hu⟩ => by
      simp only [← Category.assoc e, comp_lift, Upper.mem_meet, Upper.mem_principal] at hu
      exact ⟨p, hp, hu⟩

end EffectiveDomainTheory.Ideal
