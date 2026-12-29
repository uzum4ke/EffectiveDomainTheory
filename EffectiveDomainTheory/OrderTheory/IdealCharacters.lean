import EffectiveDomainTheory.OrderTheory.UpperCharacterAdjunction
import EffectiveDomainTheory.OrderTheory.IdealPairing
import EffectiveDomainTheory.OrderTheory.IdealCompletion
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Characters of upper presheaves are flat weights (§8.1)

The two transformations are predicate matrices on internal objects. One
pairs with an ideal; the other evaluates at principal upper presheaves.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ J : C} {ρ : SubobjectRepresentableBy Ω}
variable (P : OmegaCat ρ)

abbrev upperFrame := InternalFrame.up P

abbrev pairFamily (F : Subobject (P.carrier ⊗ J)) : Subobject ((Upper.obj P).carrier ⊗ J) :=
  Family.transpose (pairMatrix P F)

@[simp] theorem pairFamily_holds (F : Subobject (P.carrier ⊗ J))
    (U : Γ ⟶ (Upper.obj P).carrier) (j : Γ ⟶ J) :
    Family.Holds (pairFamily P F) U j ↔ Pairs P F j U :=
  Family.holds_transpose (pairMatrix P F) j U

theorem pair_isCharacter {F : Subobject (P.carrier ⊗ J)} (h : IsIdeal P F) :
    Character.IsCharacter (upperFrame P) (pairFamily P F) where
  top := by
    intro T j
    exact (pairFamily_holds ..).mpr ((flat_of_ideal P h).top j)
  meet := by
    intro T j U V
    simp only [pairFamily_holds]
    exact (flat_of_ideal P h).meet j U V
  join := by
    intro T j S
    simp only [pairFamily_holds]
    exact pairs_union P F (Family.universal ρ (Upper.obj P).carrier) j S

abbrev principalUnion (S : Subobject (P.carrier ⊗ Γ)) :=
  Upper.union P (Family.image (Upper.principal P) S)

theorem mem_principalUnion (S : Subobject (P.carrier ⊗ Γ))
    (p : Δ ⟶ P.carrier) (g : Δ ⟶ Γ) :
    Upper.Mem P p (g ≫ principalUnion P S) ↔ Locally Δ (fun T e =>
      ∃ x : T ⟶ P.carrier, Family.Holds S x (e ≫ g) ∧ P.relates x (e ≫ p)) := by
  rw [principalUnion, Upper.mem_union_image]
  simp only [Upper.mem_principal]

abbrev characterWeight (χ : Subobject ((Upper.obj P).carrier ⊗ J)) :
    Subobject (P.carrier ⊗ J) := pull (Upper.principal P ▷ J) χ

@[simp] theorem characterWeight_holds (χ : Subobject ((Upper.obj P).carrier ⊗ J))
    (p : Γ ⟶ P.carrier) (j : Γ ⟶ J) :
    Family.Holds (characterWeight P χ) p j ↔
      Family.Holds χ (p ≫ Upper.principal P) j := by
  simp only [Family.Holds, characterWeight, holds_pull, lift_whiskerRight]

private theorem character_union {χ : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h : Character.IsCharacter (upperFrame P) χ)
    (S : Subobject ((Upper.obj P).carrier ⊗ Γ)) (j : Γ ⟶ J) :
    Family.Holds χ (Upper.union P S) j ↔ Locally Γ (fun T e =>
      ∃ U : T ⟶ (Upper.obj P).carrier, Family.Holds S U e ∧ Family.Holds χ U (e ≫ j)) := by
  have hm {T : C} (e : T ⟶ Γ) (U : T ⟶ (Upper.obj P).carrier) :
      Family.Holds (Family.universal ρ (Upper.obj P).carrier) U (e ≫ classify ρ S) ↔
        Family.Holds S U e := by
    rw [← Family.holds_changeParam, Family.universal_classify]
  have he : classify ρ S ≫ (upperFrame P).join = Upper.union P S := Upper.union_eq_join P S
  rw [← he]
  simpa only [hm] using h.join j (classify ρ S)

theorem character_principalUnion {χ : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h : Character.IsCharacter (upperFrame P) χ) (S : Subobject (P.carrier ⊗ Γ)) (j : Γ ⟶ J) :
    Family.Holds χ (principalUnion P S) j ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Family.Holds S p e ∧ Family.Holds (characterWeight P χ) p (e ≫ j)) := by
  rw [principalUnion, character_union P h]
  constructor
  · intro hs
    refine hs.bind fun _ e ⟨U, hU, hχ⟩ => ?_
    exact ((Family.holds_image ..).mp hU).map fun _ d ⟨p, hp, hS⟩ => ⟨p, hS, by
      rw [characterWeight_holds, hp]
      simpa only [Category.assoc] using Family.reindex d hχ⟩
  · intro hs
    exact hs.map fun _ _ ⟨p, hp, hχ⟩ => ⟨p ≫ Upper.principal P,
      Family.image_intro _ hp, (characterWeight_holds ..).mp hχ⟩

private def bounds (a b : Γ ⟶ P.carrier) : Subobject (P.carrier ⊗ Γ) :=
  let p := fst P.carrier Γ
  let j := snd P.carrier Γ
  pull (lift (j ≫ a) p) P.matrix ⊓ pull (lift (j ≫ b) p) P.matrix

omit [MonoidalClosed C] in
@[simp] private theorem holds_bounds (a b : Γ ⟶ P.carrier)
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (bounds P a b) p j ↔ P.relates (j ≫ a) p ∧ P.relates (j ≫ b) p := by
  simp only [Family.Holds, bounds, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

private theorem meet_principalUnion (a b : Γ ⟶ P.carrier) :
    lift (a ≫ Upper.principal P) (b ≫ Upper.principal P) ≫ Upper.meet P =
      principalUnion P (bounds P a b) := by
  apply Upper.ext
  intro T e p
  rw [← Category.assoc e, comp_lift, Upper.mem_meet, mem_principalUnion]
  simp only [← Category.assoc e, Upper.mem_principal, holds_bounds]
  constructor
  · intro h
    exact Locally.here ⟨p, by simpa only [Category.id_comp] using And.intro h (P.refl p)⟩
  · intro h
    obtain ⟨U, d, hd, q, ⟨ha,hb⟩, hp⟩ := h
    exact ⟨P.reflect d (by simpa only [Category.assoc] using P.trans ha hp),
      P.reflect d (by simpa only [Category.assoc] using P.trans hb hp)⟩

private theorem top_principalUnion :
    principalUnion P (⊤ : Subobject (P.carrier ⊗ Γ)) = toUnit Γ ≫ Upper.top P := by
  apply Upper.ext
  intro T e p
  rw [mem_principalUnion]
  exact ⟨fun _ => by
    rw [← Category.assoc]
    exact Upper.mem_top P p _, fun _ =>
      Locally.here ⟨p, holds_top _, by simpa only [Category.id_comp] using P.refl p⟩⟩

theorem upper_principal_decomposition (U : Γ ⟶ (Upper.obj P).carrier) :
    principalUnion P (Family.changeParam (Upper.family P) U) = U := by
  apply Upper.ext
  intro T e p
  rw [mem_principalUnion]
  simp only [Family.holds_changeParam, Category.assoc]
  constructor
  · intro h
    obtain ⟨V, d, hd, q, hq, hqp⟩ := h
    exact Family.reflect d (Upper.upper P hqp (by simpa only [Category.assoc] using hq))
  · intro h
    exact Locally.here ⟨p, by simpa only [Category.id_comp] using And.intro h (P.refl p)⟩

theorem characterWeight_ideal {χ : Subobject ((Upper.obj P).carrier ⊗ J)}
    (h : Character.IsCharacter (upperFrame P) χ) : IsIdeal P (characterWeight P χ) where
  lower := by
    intro T j a b hab hb
    rw [characterWeight_holds] at hb ⊢
    apply Character.monotone (upperFrame P) h j _ hb
    apply (Upper.relates_iff ..).mpr
    intro U e p hp
    simp only [← Category.assoc e, Upper.mem_principal] at hp ⊢
    exact P.trans (P.reindex e hab) hp
  inhabited := by
    intro T j
    have ht := h.top j
    change Family.Holds χ (toUnit T ≫ Upper.top P) j at ht
    rw [← top_principalUnion P] at ht
    exact ((character_principalUnion P h ⊤ j).mp ht).map fun _ _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  directed := by
    intro T j a b ha hb
    have hm := (h.meet j (a ≫ Upper.principal P) (b ≫ Upper.principal P)).mpr
      ⟨(characterWeight_holds ..).mp ha, (characterWeight_holds ..).mp hb⟩
    change Family.Holds χ (lift (a ≫ Upper.principal P) (b ≫ Upper.principal P) ≫ Upper.meet P) j
      at hm
    rw [meet_principalUnion P] at hm
    exact ((character_principalUnion P h ..).mp hm).map fun _ e ⟨p, hp, hχ⟩ =>
      ⟨p, hχ, (holds_bounds ..).mp hp⟩

theorem weight_pair {F : Subobject (P.carrier ⊗ Γ)} (hF : IsIdeal P F) :
    characterWeight P (pairFamily P F) = F := by
  apply Matrix.eq_of_pairs
  intro T p j
  change Family.Holds (characterWeight P (pairFamily P F)) p j ↔ Family.Holds F p j
  rw [characterWeight_holds, pairFamily_holds, pairs_iff]
  simp only [← Category.assoc, Upper.mem_principal]
  constructor
  · intro h
    obtain ⟨V, e, he, q, hq, hpq⟩ := h
    exact Family.reflect e (hF.lower (e ≫ j) hpq hq)
  · intro h
    exact Locally.here ⟨p, by simpa only [Category.id_comp] using And.intro h (P.refl p)⟩

set_option maxHeartbeats 2500000 in
theorem pair_weight {χ : Subobject ((Upper.obj P).carrier ⊗ Γ)}
    (h : Character.IsCharacter (upperFrame P) χ) :
    pairFamily P (characterWeight P χ) = χ := by
  apply Matrix.eq_of_pairs
  intro T U j
  change Family.Holds (pairFamily P (characterWeight P χ)) U j ↔ Family.Holds χ U j
  rw [pairFamily_holds, pairs_iff]
  let S := Family.changeParam (Upper.family P) U
  have hU : principalUnion P S = U := upper_principal_decomposition P U
  have hχ := character_principalUnion P h S j
  rw [hU] at hχ
  refine Iff.trans ⟨?_, ?_⟩ hχ.symm
  · intro he
    exact he.map fun _ e ⟨p, hp, hUp⟩ => ⟨p, (Family.holds_changeParam ..).mpr hUp, hp⟩
  · intro he
    exact he.map fun _ e ⟨p, hUp, hp⟩ => ⟨p, hp, (Family.holds_changeParam ..).mp hUp⟩

/-- The pairing and evaluation at principals are two inverse
characterizations of the same internally parameterized families. -/
def idealCharacterFamilyEquiv :
    {F : Subobject (P.carrier ⊗ Γ) // IsIdeal P F} ≃o
      {χ : Subobject ((Upper.obj P).carrier ⊗ Γ) // Character.IsCharacter (upperFrame P) χ} where
  toFun F := ⟨pairFamily P F.val, pair_isCharacter P F.property⟩
  invFun χ := ⟨characterWeight P χ.val, characterWeight_ideal P χ.property⟩
  left_inv F := Subtype.ext (weight_pair P F.property)
  right_inv χ := Subtype.ext (pair_weight P χ.property)
  map_rel_iff' := by
    intro F G
    change pairFamily P F.val ≤ pairFamily P G.val ↔ F.val ≤ G.val
    constructor
    · intro h
      have hm : characterWeight P (pairFamily P F.val) ≤ characterWeight P (pairFamily P G.val) :=
        leOfHom ((Subobject.pullback (Upper.principal P ▷ Γ)).map (homOfLE h))
      simpa only [weight_pair P F.property, weight_pair P G.property] using hm
    · intro h
      apply Matrix.le_iff_pairs.mpr
      intro T U j hp
      apply (pairFamily_holds ..).mpr
      apply (pairs_iff ..).mpr
      exact ((pairs_iff ..).mp ((pairFamily_holds ..).mp hp)).map fun _ _ ⟨p, hp, hu⟩ =>
        ⟨p, Matrix.le_iff_pairs.mp h _ _ hp, hu⟩

omit [MonoidalClosed C] in
private theorem parameter_id {A : C} (F : Subobject (A ⊗ J)) :
    Family.changeParam F (𝟙 J) = F := by
  apply Matrix.eq_of_pairs
  intro T x j
  exact (Family.holds_changeParam ..).trans (by rw [Category.comp_id])

private theorem pair_reindex (F : Subobject (P.carrier ⊗ J)) (j : Γ ⟶ J) :
    pairFamily P (Family.changeParam F j) = Family.changeParam (pairFamily P F) j := by
  apply Matrix.eq_of_pairs
  intro T U e
  change Family.Holds (pairFamily P (Family.changeParam F j)) U e ↔
    Family.Holds (Family.changeParam (pairFamily P F) j) U e
  simp only [Family.holds_changeParam, pairFamily_holds, pairs_iff, Category.assoc]

private theorem weight_reindex (χ : Subobject ((Upper.obj P).carrier ⊗ J)) (j : Γ ⟶ J) :
    characterWeight P (Family.changeParam χ j) = Family.changeParam (characterWeight P χ) j := by
  apply Matrix.eq_of_pairs
  intro T p e
  change Family.Holds (characterWeight P (Family.changeParam χ j)) p e ↔
    Family.Holds (Family.changeParam (characterWeight P χ) j) p e
  simp only [Family.holds_changeParam, characterWeight_holds]

private def toCharacterArrow : (obj P).carrier ⟶ (Character.obj (upperFrame P)).carrier :=
  Character.encode (upperFrame P) (pairFamily P (family P)) (pair_isCharacter P (by
    simpa only [parameter_id] using isIdeal P (𝟙 (obj P).carrier)))

private def toIdealArrow : (Character.obj (upperFrame P)).carrier ⟶ (obj P).carrier :=
  encode P (characterWeight P (Character.family (upperFrame P))) (characterWeight_ideal P (by
    simpa only [parameter_id] using Character.isCharacter (upperFrame P)
      (𝟙 (Character.obj (upperFrame P)).carrier)))

private theorem toCharacterArrow_family :
    Family.changeParam (Character.family (upperFrame P)) (toCharacterArrow P) =
      pairFamily P (family P) := by
  rw [toCharacterArrow, Character.encode, Family.restrict_encode]

private theorem toIdealArrow_family :
    Family.changeParam (family P) (toIdealArrow P) =
      characterWeight P (Character.family (upperFrame P)) := by
  rw [toIdealArrow, encode, Family.restrict_encode]

private theorem toCharacter_family (I : Γ ⟶ (obj P).carrier) :
    Family.changeParam (Character.family (upperFrame P)) (I ≫ toCharacterArrow P) =
      pairFamily P (Family.changeParam (family P) I) := by
  rw [← Family.changeParam_comp, pair_reindex, toCharacterArrow_family]

private theorem toIdeal_family (χ : Γ ⟶ (Character.obj (upperFrame P)).carrier) :
    Family.changeParam (family P) (χ ≫ toIdealArrow P) =
      characterWeight P (Family.changeParam (Character.family (upperFrame P)) χ) := by
  rw [← Family.changeParam_comp, weight_reindex, toIdealArrow_family]

theorem toCharacter_holds (I : Γ ⟶ (obj P).carrier) (U : Γ ⟶ (Upper.obj P).carrier) :
    Character.Holds (upperFrame P) U (I ≫ toCharacterArrow P) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Mem P p (e ≫ I) ∧ Upper.Mem P p (e ≫ U)) := by
  change Family.Holds (Character.family (upperFrame P)) U (I ≫ toCharacterArrow P) ↔ _
  rw [← Category.id_comp (I ≫ toCharacterArrow P), ← Family.holds_changeParam, toCharacter_family,
    pairFamily_holds, pairs_iff]
  simp only [Family.holds_changeParam, Category.comp_id]

theorem toIdeal_mem (χ : Γ ⟶ (Character.obj (upperFrame P)).carrier) (p : Γ ⟶ P.carrier) :
    Mem P p (χ ≫ toIdealArrow P) ↔ Character.Holds (upperFrame P) (p ≫ Upper.principal P) χ := by
  change Family.Holds (family P) p (χ ≫ toIdealArrow P) ↔ _
  rw [← Category.id_comp (χ ≫ toIdealArrow P), ← Family.holds_changeParam, toIdeal_family,
    characterWeight_holds, Family.holds_changeParam, Category.id_comp]

/-- Pairing with an ideal, as a map of internal Ω-categories. -/
def toCharacter : obj P ⟶ Character.obj (upperFrame P) :=
  OmegaFunctor.ofArrow (toCharacterArrow P) (by
    intro T I J h
    apply (Character.relates_iff ..).mpr
    intro U e V hV
    rw [← Category.assoc e, toCharacter_holds] at hV ⊢
    exact hV.map fun _ d ⟨p, hp, hv⟩ => ⟨p, by
      simpa only [Category.assoc] using (relates_iff P I J).mp h (d ≫ e) p (by
        simpa only [Category.assoc] using hp), hv⟩)

/-- Evaluating a character at the principal upper predicates. -/
def fromCharacter : Character.obj (upperFrame P) ⟶ obj P :=
  OmegaFunctor.ofArrow (toIdealArrow P) (by
    intro T χ ψ h
    apply (relates_iff ..).mpr
    intro U e p hp
    rw [← Category.assoc e, toIdeal_mem] at hp ⊢
    exact (Character.relates_iff ..).mp h e (p ≫ Upper.principal P) hp)

/-- The characters and ideals have isomorphic represented carriers and homs. -/
def idealCharacterIso : obj P ≅ Character.obj (upperFrame P) where
  hom := toCharacter P
  inv := fromCharacter P
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply Family.restrict_ext (S := locus P)
    change Family.changeParam (family P) (toCharacterArrow P ≫ toIdealArrow P) = _
    rw [toIdeal_family, toCharacterArrow_family, OmegaFunctor.arrow_id, parameter_id, weight_pair]
    simpa only [parameter_id] using isIdeal P (𝟙 (obj P).carrier)
  inv_hom_id := by
    apply OmegaFunctor.ext
    apply Family.restrict_ext (S := Character.locus (upperFrame P))
    change Family.changeParam (Character.family (upperFrame P))
      (toIdealArrow P ≫ toCharacterArrow P) = _
    rw [toCharacter_family, toIdealArrow_family, OmegaFunctor.arrow_id, parameter_id, pair_weight]
    simpa only [parameter_id] using Character.isCharacter (upperFrame P) (𝟙 _)

open InternalFrame

theorem toCharacter_natural {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    completionFunctor.map f ≫ toCharacter Q =
      toCharacter P ≫ characterPullback (upperPullback f) := by
  apply OmegaFunctor.ext
  apply Family.restrict_ext (S := Character.locus (upperFrame Q))
  apply Matrix.eq_of_pairs
  intro T U I
  simp only [Family.holds_changeParam, OmegaFunctor.arrow_comp, ← Category.assoc]
  change Character.Holds (upperFrame Q) U
    ((I ≫ (completionFunctor.map f).arrow) ≫ toCharacterArrow Q) ↔
    Character.Holds (upperFrame Q) U
      ((I ≫ toCharacterArrow P) ≫ (characterPullback (upperPullback f)).arrow)
  rw [toCharacter_holds, holds_characterPullback, toCharacter_holds]
  have hi {V : C} (e : V ⟶ T) (p : V ⟶ P.carrier) :
      Upper.Mem P p (e ≫ (U ≫ (upperPullback f).arrow.arrow)) ↔
        Upper.Mem Q (p ≫ f.arrow) (e ≫ U) := by
    rw [← Category.assoc e, mem_upperPullback]
  simp only [hi]
  constructor
  · intro h
    refine h.bind fun V e ⟨q, hq, hU⟩ => ?_
    rw [← Category.assoc e, mem_lowerImage] at hq
    exact hq.map fun W d ⟨p, hp, hqp⟩ => ⟨p, by simpa only [Category.assoc] using hp,
      Upper.upper Q hqp (by simpa only [Category.assoc] using Family.reindex d hU)⟩
  · intro h
    refine h.map fun V e ⟨p, hp, hU⟩ => ⟨p ≫ f.arrow, ?_, hU⟩
    rw [← Category.assoc e]
    exact mem_lowerImage_of_mem f hp

/-- The transposition-induced submonad and the represented ideal endofunctor
are naturally isomorphic by the pairing. -/
def idealCharacterNatIso : (completionFunctor (ρ := ρ)) ≅ upperFunctor ρ ⋙ characterFunctor ρ :=
  NatIso.ofComponents idealCharacterIso (fun f => toCharacter_natural f)

theorem yoneda_toCharacter :
    yoneda P ≫ toCharacter P = transposeToCharacters (𝟙 (upperFrame P)) := by
  apply OmegaFunctor.ext
  apply Family.restrict_ext (S := Character.locus (upperFrame P))
  apply Matrix.eq_of_pairs
  intro T U p
  simp only [Family.holds_changeParam, OmegaFunctor.arrow_comp, ← Category.assoc]
  change Character.Holds (upperFrame P) U ((p ≫ (yoneda P).arrow) ≫ toCharacterArrow P) ↔
    Character.Holds (upperFrame P) U (p ≫ (transposeToCharacters (𝟙 (upperFrame P))).arrow)
  rw [toCharacter_holds, holds_transposeToCharacters, Hom.arrow_id, OmegaFunctor.arrow_id,
    Category.comp_id]
  constructor
  · rintro ⟨V, e, he, q, hq, hU⟩
    rw [← Category.assoc e, mem_yoneda] at hq
    exact Family.reflect e (Upper.upper P hq hU)
  · intro h
    refine Locally.here ⟨p, ?_, by simpa only [Category.id_comp] using h⟩
    rw [Category.id_comp, mem_yoneda]
    exact P.refl _

private abbrev evaluationFrame : upperFrame P ⟶ up (Character.obj (upperFrame P)) :=
  transposeToUpper (𝟙 (Character.obj (upperFrame P)))

private theorem evaluation_pull (I : Γ ⟶ (obj P).carrier) (U : Γ ⟶ (Upper.obj P).carrier) :
    Upper.Mem (obj P) I ((U ≫ (evaluationFrame P).arrow.arrow) ≫
      (upperPullback (toCharacter P)).arrow.arrow) ↔
      Character.Holds (upperFrame P) U (I ≫ toCharacterArrow P) := by
  rw [mem_upperPullback]
  refine (mem_transposeToUpper (𝟙 (Character.obj (upperFrame P))) (I ≫ toCharacterArrow P) U).trans
    ?_
  rw [OmegaFunctor.arrow_id, Category.comp_id]

theorem union_toCharacter : (completionMonad.μ.app P) ≫ toCharacter P =
    toCharacter (obj P) ≫ characterPullback (upperPullback (toCharacter P)) ≫
      characterPullback (evaluationFrame P) := by
  apply OmegaFunctor.ext
  apply Family.restrict_ext (S := Character.locus (upperFrame P))
  apply Matrix.eq_of_pairs
  intro T U J
  simp only [Family.holds_changeParam, OmegaFunctor.arrow_comp, ← Category.assoc]
  change Character.Holds (upperFrame P) U
    ((J ≫ (completionMonad.μ.app P).arrow) ≫ toCharacterArrow P) ↔
    Character.Holds (upperFrame P) U (((J ≫ toCharacterArrow (obj P)) ≫
      (characterPullback (upperPullback (toCharacter P))).arrow) ≫
        (characterPullback (evaluationFrame P)).arrow)
  rw [toCharacter_holds, holds_characterPullback, holds_characterPullback, toCharacter_holds]
  have he {V : C} (e : V ⟶ T) (I : V ⟶ (obj P).carrier) :
      Upper.Mem (obj P) I (e ≫ (U ≫ (evaluationFrame P).arrow.arrow) ≫
        (upperPullback (toCharacter P)).arrow.arrow) ↔
        Character.Holds (upperFrame P) (e ≫ U) (I ≫ toCharacterArrow P) := by
    simpa only [Category.assoc] using evaluation_pull P I (e ≫ U)
  simp only [he, toCharacter_holds]
  constructor
  · intro h
    refine h.bind fun V e ⟨p, hp, hU⟩ => ?_
    rw [← Category.assoc e, mem_union] at hp
    exact hp.map fun W d ⟨I, hI, hpI⟩ => ⟨I, by simpa only [Category.assoc] using hI,
      Locally.here ⟨d ≫ p, by
        simpa only [Category.id_comp, Category.assoc] using And.intro hpI (Family.reindex d hU)⟩⟩
  · intro h
    refine h.bind fun V e ⟨I, hI, hPair⟩ => ?_
    refine hPair.map fun W d ⟨p, hp, hU⟩ => ⟨p, ?_, by simpa only [Category.assoc] using hU⟩
    rw [← Category.assoc (d ≫ e), mem_union]
    exact Locally.here ⟨d ≫ I, by
      simpa only [Category.id_comp, Category.assoc] using And.intro (mem_reindex (obj P) hI d) hp⟩

/-- The monad induced by the upper-predicate/character adjunction is the
same ordinary ideal monad, including its unit and multiplication. -/
def upperCharacterMonadIso : (completionMonad (ρ := ρ)) ≅ (upperCharacterAdjunction ρ).toMonad := by
  refine MonadIso.mk (idealCharacterNatIso (ρ := ρ)) ?_ ?_
  · intro P
    change yoneda P ≫ toCharacter P = transposeToCharacters ((𝟙 ((upperFunctor ρ).obj P)).unop)
    rw [CategoryTheory.unop_id]
    exact yoneda_toCharacter P
  · intro P
    change completionMonad.μ.app P ≫ toCharacter P =
      (completionFunctor.map (toCharacter P) ≫ toCharacter (Character.obj (upperFrame P))) ≫
        characterPullback (evaluationFrame P)
    rw [toCharacter_natural, Category.assoc]
    exact union_toCharacter P

end EffectiveDomainTheory.Ideal
