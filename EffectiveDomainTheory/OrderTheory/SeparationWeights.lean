import EffectiveDomainTheory.OrderTheory.Separation
import EffectiveDomainTheory.OrderTheory.FrameHomomorphisms

/-! # Presheaves and ideals descend to the separated quotient (§7) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v

namespace EffectiveDomainTheory.Presheaf

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}
variable {P Q : OmegaCat ρ}

abbrev IsLower (P : OmegaCat ρ) (F : Subobject (P.carrier ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (j : T ⟶ Γ) (x y : T ⟶ P.carrier),
    P.relates x y → Family.Holds F y j → Family.Holds F x j

private abbrev pullWeight (f : P ⟶ Q) (F : Subobject (Q.carrier ⊗ Γ)) : Subobject (P.carrier ⊗ Γ) :=
  pull (f.arrow ▷ Γ) F

@[simp] private theorem holds_pullWeight (f : P ⟶ Q) (F : Subobject (Q.carrier ⊗ Γ))
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (pullWeight f F) p j ↔ Family.Holds F (p ≫ f.arrow) j := by
  simp only [Family.Holds, pullWeight, holds_pull, lift_whiskerRight]

private theorem pull_lower (f : P ⟶ Q) {F : Subobject (Q.carrier ⊗ Γ)} (hF : IsLower Q F) :
    IsLower P (pullWeight f F) := by
  intro T j p q h hp
  rw [holds_pullWeight] at hp ⊢
  exact hF j _ _ (f.map_rel h) hp

private abbrev Reflects (f : P ⟶ Q) : Prop :=
  ∀ ⦃T : C⦄ {a b : T ⟶ P.carrier}, Q.relates (a ≫ f.arrow) (b ≫ f.arrow) → P.relates a b

private theorem image_lower (f : P ⟶ Q) [IsRegularEpi f.arrow] (hf : Reflects f)
    {F : Subobject (P.carrier ⊗ Γ)} (hF : IsLower P F) : IsLower Q (Family.image f.arrow F) := by
  intro T j x y hxy hy
  obtain ⟨U, e, he, p, hp, hFp⟩ := (Family.holds_image ..).mp hy
  let s := localRepresentative f.arrow (e ≫ x)
  let := s.isRegularEpi
  have h : P.relates s.representative (s.cover ≫ p) := by
    apply hf
    rw [s.comm, Category.assoc, hp]
    exact Q.reindex s.cover (Q.reindex e hxy)
  have hm := Family.image_intro f.arrow (hF (s.cover ≫ e ≫ j) _ _ h (Family.reindex s.cover hFp))
  rw [s.comm] at hm
  exact Family.reflect e (Family.reflect s.cover hm)

private theorem pull_image_lower (f : P ⟶ Q) (hf : Reflects f)
    {F : Subobject (P.carrier ⊗ Γ)} (hF : IsLower P F) :
    pullWeight f (Family.image f.arrow F) = F := by
  apply Matrix.eq_of_pairs
  intro T p j
  change Family.Holds (pullWeight f (Family.image f.arrow F)) p j ↔ Family.Holds F p j
  rw [holds_pullWeight]
  constructor
  · intro h
    obtain ⟨U, e, he, q, hq, hqF⟩ := (Family.holds_image ..).mp h
    have hqp : P.relates (e ≫ p) q := hf (by
      rw [Category.assoc, hq]
      exact Q.refl _)
    exact Family.reflect e (hF (e ≫ j) _ _ hqp hqF)
  · exact Family.image_intro f.arrow

private theorem image_pull (f : P ⟶ Q) [IsRegularEpi f.arrow] (F : Subobject (Q.carrier ⊗ Γ)) :
    Family.image f.arrow (pullWeight f F) = F := by
  apply Matrix.eq_of_pairs
  intro T q j
  change Family.Holds (Family.image f.arrow (pullWeight f F)) q j ↔ Family.Holds F q j
  rw [Family.holds_image]
  constructor
  · rintro ⟨U, e, he, p, hp, hF⟩
    rw [holds_pullWeight, hp] at hF
    exact Family.reflect e hF
  · intro h
    let s := localRepresentative f.arrow q
    let := s.isRegularEpi
    refine ⟨_, s.cover, inferInstance, s.representative, s.comm, ?_⟩
    rw [holds_pullWeight, s.comm]
    exact Family.reindex s.cover h

private theorem image_le_image (f : P ⟶ Q) {F G : Subobject (P.carrier ⊗ Γ)} (h : F ≤ G) :
    Family.image f.arrow F ≤ Family.image f.arrow G := by
  apply Matrix.le_iff_pairs.mpr
  intro T q j hq
  apply (Family.holds_image ..).mpr
  exact ((Family.holds_image ..).mp hq).map fun _ e ⟨p, hp, hF⟩ =>
    ⟨p, hp, Matrix.le_iff_pairs.mp h p (e ≫ j) hF⟩

private theorem image_le_image_iff (f : P ⟶ Q) (hf : Reflects f)
    {F G : Subobject (P.carrier ⊗ Γ)} (hF : IsLower P F) (hG : IsLower P G) :
    Family.image f.arrow F ≤ Family.image f.arrow G ↔ F ≤ G := by
  refine ⟨?_, image_le_image f⟩
  intro h
  have hp : pullWeight f (Family.image f.arrow F) ≤ pullWeight f (Family.image f.arrow G) :=
    leOfHom ((Subobject.pullback (f.arrow ▷ Γ)).map (homOfLE h))
  simpa only [pull_image_lower f hf hF, pull_image_lower f hf hG] using hp

private def lowerDescent (f : P ⟶ Q) [IsRegularEpi f.arrow] (hf : Reflects f) :
    {F : Subobject (P.carrier ⊗ Γ) // IsLower P F} ≃o
    {F : Subobject (Q.carrier ⊗ Γ) // IsLower Q F} where
  toFun F := ⟨Family.image f.arrow F.val, image_lower f hf F.property⟩
  invFun F := ⟨pullWeight f F.val, pull_lower f F.property⟩
  left_inv F := Subtype.ext (pull_image_lower f hf F.property)
  right_inv F := Subtype.ext (image_pull f F.val)
  map_rel_iff' := by
    intro F G
    exact image_le_image_iff f hf F.property G.property

private theorem ideal_lower {F : Subobject (P.carrier ⊗ Γ)} (hF : Ideal.IsIdeal P F) :
    IsLower P F := by
  intro T j p q
  exact hF.lower j

private theorem image_ideal (f : P ⟶ Q) [IsRegularEpi f.arrow] (hf : Reflects f)
    {F : Subobject (P.carrier ⊗ Γ)} (hF : Ideal.IsIdeal P F) :
    Ideal.IsIdeal Q (Family.image f.arrow F) where
  lower := by
    intro T j a b h hab
    exact image_lower f hf (ideal_lower hF) j a b h hab
  inhabited j := (hF.inhabited j).map fun _ _ ⟨p, hp⟩ =>
    ⟨p ≫ f.arrow, Family.image_intro f.arrow hp⟩
  directed := by
    intro T j x y hx hy
    refine ((Family.holds_image ..).mp hx).bind fun U e ⟨p, hp, hF₁⟩ => ?_
    refine ((Family.holds_image ..).mp (Family.reindex e hy)).bind fun V d ⟨q, hq, hF₂⟩ => ?_
    refine (hF.directed (d ≫ e ≫ j) (Family.reindex d hF₁) hF₂).map
      fun W a ⟨r, hr, hpr, hqr⟩ => ?_
    refine ⟨r ≫ f.arrow, ?_, ?_, ?_⟩
    · simpa only [Category.assoc] using Family.image_intro f.arrow hr
    · have h := f.map_rel hpr
      simpa only [Category.assoc, hp] using h
    · have h := f.map_rel hqr
      simpa only [Category.assoc, hq] using h

private theorem pull_ideal (f : P ⟶ Q) [IsRegularEpi f.arrow] (hf : Reflects f)
    {F : Subobject (Q.carrier ⊗ Γ)} (hF : Ideal.IsIdeal Q F) :
    Ideal.IsIdeal P (pullWeight f F) where
  lower := by
    intro T j a b h hab
    exact pull_lower f (ideal_lower hF) j a b h hab
  inhabited := by
    intro T j
    refine (hF.inhabited j).bind fun U e ⟨p, hp⟩ => ?_
    let s := localRepresentative f.arrow p
    let := s.isRegularEpi
    exact ⟨_, s.cover, inferInstance, s.representative, by
      rw [holds_pullWeight, s.comm]
      simpa only [Category.assoc] using Family.reindex s.cover hp⟩
  directed := by
    intro T j p q hp hq
    refine (hF.directed j ((holds_pullWeight ..).mp hp) ((holds_pullWeight ..).mp hq)).bind
      fun U e ⟨r, hr, hpr, hqr⟩ => ?_
    let s := localRepresentative f.arrow r
    let := s.isRegularEpi
    refine ⟨_, s.cover, inferInstance, s.representative, ?_, hf ?_, hf ?_⟩
    · rw [holds_pullWeight, s.comm]
      simpa only [Category.assoc] using Family.reindex s.cover hr
    · simpa only [s.comm, Category.assoc] using Q.reindex s.cover hpr
    · simpa only [s.comm, Category.assoc] using Q.reindex s.cover hqr

open OmegaCat

variable [MonoidalClosed C]

/-- Inverse image and regular image identify lower presheaves across separation, in every context.
-/
def separatedLower (P : OmegaCat ρ) :
    {F : Subobject (P.carrier ⊗ Γ) // IsLower P F} ≃o
      {F : Subobject ((separation P).carrier ⊗ Γ) // IsLower (separation P) F} := by
  let f := separationFunctor P
  letI : IsRegularEpi f.arrow := inferInstanceAs (IsRegularEpi (separationArrow P))
  exact lowerDescent f (fun _ _ _ h => (separation_relates ..).mp h)

private def oppositeSeparation (P : OmegaCat ρ) : P.opposite ⟶ (separation P).opposite :=
  OmegaFunctor.ofArrow (separationArrow P) (fun _ _ _ h => (OmegaCat.opposite_relates ..).mpr
    ((separationFunctor P).map_rel ((OmegaCat.opposite_relates ..).mp h)))

/-- The same descent in the opposite variance identifies upper presheaves. -/
def separatedUpper (P : OmegaCat ρ) :
    {F : Subobject (P.carrier ⊗ Γ) // IsLower P.opposite F} ≃o
      {F : Subobject ((separation P).carrier ⊗ Γ) // IsLower (separation P).opposite F} := by
  letI : IsRegularEpi (oppositeSeparation P).arrow :=
    inferInstanceAs (IsRegularEpi (separationArrow P))
  exact lowerDescent (oppositeSeparation P) (fun _ _ _ h => (OmegaCat.opposite_relates ..).mpr
    ((separation_relates ..).mp ((OmegaCat.opposite_relates ..).mp h)))

/-- Inhabitedness and directedness also descend and pull back through separation. -/
def separatedIdeals (P : OmegaCat ρ) :
    {F : Subobject (P.carrier ⊗ Γ) // Ideal.IsIdeal P F} ≃o
      {F : Subobject ((separation P).carrier ⊗ Γ) // Ideal.IsIdeal (separation P) F} := by
  let f := separationFunctor P
  letI : IsRegularEpi f.arrow := inferInstanceAs (IsRegularEpi (separationArrow P))
  have hf : Reflects f := fun _ _ _ h => (separation_relates ..).mp h
  exact {
    toFun := fun F => ⟨Family.image f.arrow F.val, image_ideal f hf F.property⟩
    invFun := fun F => ⟨pullWeight f F.val, pull_ideal f hf F.property⟩
    left_inv := fun F => Subtype.ext (pull_image_lower f hf (ideal_lower F.property))
    right_inv := fun F => Subtype.ext (image_pull f F.val)
    map_rel_iff' := fun {F G} =>
      image_le_image_iff f hf (ideal_lower F.property) (ideal_lower G.property) }

end EffectiveDomainTheory.Presheaf
