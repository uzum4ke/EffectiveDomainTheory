import EffectiveDomainTheory.DomainTheory.ApproximableMaps
import EffectiveDomainTheory.OrderTheory.Interpolation

/-!
# Concrete bases and reconstruction (§19.2)

A family `κ : B → D` into a continuous dcpo is a *Scott basis* when every Scott open satisfies

  `U(x) ⇔ ∃b : B [U(κb) ∧ κb ≪ x]`.                                                    (19.6)

`B` carries the induced preorder `a ≤ b ⇔ κa ≤ κb`. No injectivity of `κ` is required:
the induced Ω-category need not be separated.

* The basic predicates `x ↦ d ≪ x` are Scott open, uniformly in `d` (`Ideal.isScott_wayAbove`).
* **Theorem 19.12.** `ρ(a, b) ⇔ κa ≪ κb`, read as `r(b)(a) = ρ(a, b)`, is an approximation
  idempotent (`IsScottBasis.presentation`), and `D ≅ D_r` by `x ↦ W_x = {b | κb ≪ x}` and
  `I ↦ ⋁_{b∈I} κb` (`IsScottBasis.iso`). The isomorphism sends `κb` to `r(b)`.
* The effective clause. `D` is equipped with the Scott opens whose traces along `κ` are
  `Σ`-valued (`IsScottBasis.obs`). With that structure the isomorphism is one of observed
  dcpos, hence of effective dcpos (`IsScottBasis.observedIso`, `IsScottBasis.effectiveIso`).
  When `B` is overt and `ρ` is `Σ`-classified, the presentation is effective
  (`IsScottBasis.presentation_isEffective`, `IsScottBasis.effectiveBasisIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Ideal

variable (D : Algebra ρ)

/-! ## The basic Scott opens `x ↦ d ≪ x` -/

/-- The family `{(x, d) | d ≪ x}` on `D × D`, the parameter `d` second. -/
def wayAboveFamily : Subobject (D.A.carrier ⊗ D.A.carrier) :=
  pull (lift (snd _ _) (fst _ _)) (wayBelow D).relation

theorem holds_wayAboveFamily (x d : Γ ⟶ D.A.carrier) :
    Family.Holds (wayAboveFamily D) x d ↔ (wayBelow D).Holds d x := by
  change (pull _ _).Factors (lift x d) ↔ _
  rw [holds_pull, comp_lift, lift_snd, lift_fst]

/-- The basic predicates `x ↦ d ≪ x`, uniformly in `d`, as a map `D → Up(D)`. -/
def wayAbove : D.A.carrier ⟶ (Upper.obj D.A).carrier :=
  Upper.encode D.A (wayAboveFamily D) (by
    intro T d x y hxy hx
    rw [holds_wayAboveFamily] at hx ⊢
    exact (wayBelow D).upper hx hxy)

@[simp] theorem mem_wayAbove (d x : Γ ⟶ D.A.carrier) :
    Upper.Mem D.A x (d ≫ wayAbove D) ↔ (wayBelow D).Holds d x := by
  rw [wayAbove, Upper.mem_encode, holds_wayAboveFamily]

/-- §19.2: the basic predicates `x ↦ d ≪ x` are Scott open, uniformly in `d`. Monotonicity of
`≪` gives upperness. Interpolation followed by the defining directed-supremum test for `≪`
proves inaccessibility. -/
theorem isScott_wayAbove (h : IsContinuous D) : Upper.IsScott D (wayAbove D) := by
  apply Upper.ext
  intro T e K
  rw [← Category.assoc, Upper.mem_comap, ← Category.assoc, Upper.mem_dagger, mem_wayAbove]
  constructor
  · intro he
    exact (wayBelow_inaccessible D h he).map fun V d ⟨p, hp, hdp⟩ =>
      ⟨p, hp, by rw [← Category.assoc, mem_wayAbove]; exact hdp⟩
  · rintro ⟨V, d, hd, p, hp, hdp⟩
    rw [← Category.assoc, mem_wayAbove] at hdp
    apply (wayBelow D).reflect d
    have hle := le_sup D hp
    exact (wayBelow D).upper hdp (by simpa only [Category.assoc] using hle)

/-- The basic Scott open `z ↦ d ≪ z` at a generalized element `d`. -/
theorem isScott_wayAbove_at (h : IsContinuous D) (d : Γ ⟶ D.A.carrier) :
    Upper.IsScott D (d ≫ wayAbove D) :=
  (isScott_wayAbove D h).substitute d

end Ideal

/-! ## Scott bases (19.6) -/

section Basis

variable (D : Ideal.Algebra ρ) {B : C} (κ : B ⟶ D.A.carrier)

/-- (19.6): `κ : B → D` is a Scott basis when every Scott open satisfies
`U(x) ⇔ ∃b : B [U(κb) ∧ κb ≪ x]`. -/
def IsScottBasis : Prop :=
  ∀ ⦃T : C⦄ (U : T ⟶ (Upper.obj D.A).carrier), Upper.IsScott D U → ∀ x : T ⟶ D.A.carrier,
    (Upper.Mem D.A x U ↔ Locally T (fun V e => ∃ b : V ⟶ B,
      Upper.Mem D.A (b ≫ κ) (e ≫ U) ∧ (Ideal.wayBelow D).Holds (b ≫ κ) (e ≫ x)))

namespace IsScottBasis

/-- The basis `B` with the induced preorder `a ≤ b ⇔ κa ≤ κb`. -/
abbrev basis : OmegaCat ρ := D.A.induced κ

@[simp] theorem inductionMap_arrow : (D.A.inductionMap κ).arrow = κ := rfl

variable {D κ}

/-- The reverse implication of (19.6) holds for every family. A Scott basis is therefore a family
satisfying the forward implication. -/
theorem of_forall
    (h : ∀ ⦃T : C⦄ (U : T ⟶ (Upper.obj D.A).carrier), Upper.IsScott D U →
      ∀ x : T ⟶ D.A.carrier, Upper.Mem D.A x U → Locally T (fun V e => ∃ b : V ⟶ B,
        Upper.Mem D.A (b ≫ κ) (e ≫ U) ∧ (Ideal.wayBelow D).Holds (b ≫ κ) (e ≫ x))) :
    IsScottBasis D κ := by
  intro T U hU x
  refine ⟨h U hU x, ?_⟩
  rintro ⟨V, e, he, b, hbU, hbx⟩
  apply Family.reflect e
  exact Upper.upper D.A (Ideal.wayBelow_le D hbx) hbU

/-- The basis equation for a basic open `z ↦ d ≪ z`. -/
theorem wayBelow (hb : IsScottBasis D κ) (h : Ideal.IsContinuous D) {d x : Γ ⟶ D.A.carrier}
    (hdx : (Ideal.wayBelow D).Holds d x) :
    Locally Γ (fun V e => ∃ b : V ⟶ B, (Ideal.wayBelow D).Holds (e ≫ d) (b ≫ κ) ∧
      (Ideal.wayBelow D).Holds (b ≫ κ) (e ≫ x)) :=
  ((hb _ (Ideal.isScott_wayAbove_at D h d) x).mp ((Ideal.mem_wayAbove ..).mpr hdx)).map
    fun _ e ⟨b, hbU, hbx⟩ => ⟨b, by rwa [← Category.assoc, Ideal.mem_wayAbove] at hbU, hbx⟩

/-- The basis equation for the meet of two basic opens. -/
theorem wayBelow₂ (hb : IsScottBasis D κ) (h : Ideal.IsContinuous D) {d d' x : Γ ⟶ D.A.carrier}
    (hdx : (Ideal.wayBelow D).Holds d x) (hdx' : (Ideal.wayBelow D).Holds d' x) :
    Locally Γ (fun V e => ∃ b : V ⟶ B, (Ideal.wayBelow D).Holds (e ≫ d) (b ≫ κ) ∧
      (Ideal.wayBelow D).Holds (e ≫ d') (b ≫ κ) ∧ (Ideal.wayBelow D).Holds (b ≫ κ) (e ≫ x)) := by
  have hU : Upper.IsScott D
      (lift (d ≫ Ideal.wayAbove D) (d' ≫ Ideal.wayAbove D) ≫ Upper.meet D.A) :=
    (Ideal.isScott_wayAbove_at D h d).meet (Ideal.isScott_wayAbove_at D h d')
  have hx : Upper.Mem D.A x
      (lift (d ≫ Ideal.wayAbove D) (d' ≫ Ideal.wayAbove D) ≫ Upper.meet D.A) :=
    (Upper.mem_meet ..).mpr ⟨(Ideal.mem_wayAbove ..).mpr hdx, (Ideal.mem_wayAbove ..).mpr hdx'⟩
  refine ((hb _ hU x).mp hx).map fun _ e ⟨b, hbU, hbx⟩ => ?_
  rw [← Category.assoc, comp_lift, Upper.mem_meet, ← Category.assoc, Ideal.mem_wayAbove,
    ← Category.assoc, Ideal.mem_wayAbove] at hbU
  exact ⟨b, hbU.1, hbU.2, hbx⟩

/-- (19.6) applied to the top open. -/
theorem inhabited (hb : IsScottBasis D κ) (x : Γ ⟶ D.A.carrier) :
    Locally Γ (fun V e => ∃ b : V ⟶ B, (Ideal.wayBelow D).Holds (b ≫ κ) (e ≫ x)) :=
  ((hb _ (Upper.isScott_top (D := D)) x).mp (Upper.mem_top D.A x (toUnit Γ))).map
    fun _ _ ⟨b, _, hbx⟩ => ⟨b, hbx⟩

end IsScottBasis

end Basis

/-! ## Theorem 19.12 -/

namespace IsScottBasis

section Reconstruction

variable {D : Ideal.Algebra ρ} {B : C} {κ : B ⟶ D.A.carrier}

variable (κ) in
/-- The family `{(b, x) | κb ≪ x}` on `B × D`. -/
def family : Subobject ((basis D κ).carrier ⊗ D.A.carrier) :=
  pull (lift (fst _ _ ≫ κ) (snd _ _)) (Ideal.wayBelow D).relation

theorem holds_family (b : Γ ⟶ (basis D κ).carrier) (x : Γ ⟶ D.A.carrier) :
    Family.Holds (family κ) b x ↔ (Ideal.wayBelow D).Holds (b ≫ κ) x := by
  change (pull _ _).Factors (lift b x) ↔ _
  rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd]

variable (h : Ideal.IsContinuous D) (hb : IsScottBasis D κ)

include h hb in
/-- Proof of Theorem 19.12: `W_x = {b | κb ≪ x}` is an ideal of `B`. It is inhabited by (19.6)
for the top open, lower since `κa ≤ κb ≪ x ⇒ κa ≪ x`, and directed by (19.6) for
`{z | κb ≪ z} ∩ {z | κc ≪ z}`. -/
theorem family_isIdeal : Ideal.IsIdeal (basis D κ) (family κ) where
  lower j a b hab hbj := by
    rw [holds_family] at hbj ⊢
    exact (Ideal.wayBelow D).lower ((OmegaCat.induced_relates ..).mp hab) hbj
  inhabited j := (hb.inhabited j).map fun _ _ ⟨b, hbx⟩ => ⟨b, (holds_family ..).mpr hbx⟩
  directed j a b ha hb' := by
    rw [holds_family] at ha hb'
    refine (hb.wayBelow₂ h ha hb').map fun _ e ⟨c, hac, hbc, hcx⟩ =>
      ⟨c, (holds_family ..).mpr hcx, ?_, ?_⟩
    · exact (OmegaCat.induced_relates ..).mpr
        (by simpa only [Category.assoc] using Ideal.wayBelow_le D hac)
    · exact (OmegaCat.induced_relates ..).mpr
        (by simpa only [Category.assoc] using Ideal.wayBelow_le D hbc)

/-- Theorem 19.12: `x ↦ W_x = {b | κb ≪ x}`, a monotone map `D → Idl(B)`. -/
def ideal : D.A ⟶ Ideal.obj (basis D κ) :=
  OmegaFunctor.ofArrow (Ideal.encode (basis D κ) (family κ) (family_isIdeal h hb)) (by
    intro T x y hxy
    apply (Ideal.relates_iff ..).mpr
    intro V e b hbx
    simp only [← Category.assoc e, Ideal.mem_encode, holds_family] at hbx ⊢
    exact (Ideal.wayBelow D).upper hbx (D.A.reindex e hxy))

@[simp] theorem mem_ideal (b : Γ ⟶ (basis D κ).carrier) (x : Γ ⟶ D.A.carrier) :
    Ideal.Mem (basis D κ) b (x ≫ (ideal h hb).arrow) ↔ (Ideal.wayBelow D).Holds (b ≫ κ) x := by
  change Ideal.Mem _ b (x ≫ Ideal.encode (basis D κ) (family κ) (family_isIdeal h hb)) ↔ _
  rw [Ideal.mem_encode, holds_family]

/-- Theorem 19.12: `r(b) = W_{κb}`, so that `r(b)(a) = ρ(a, b) ⇔ κa ≪ κb`. -/
def approx : basis D κ ⟶ Ideal.obj (basis D κ) := D.A.inductionMap κ ≫ ideal h hb

theorem mem_approx (a b : Γ ⟶ (basis D κ).carrier) :
    Ideal.Mem (basis D κ) a (b ≫ (approx h hb).arrow) ↔
      (Ideal.wayBelow D).Holds (a ≫ κ) (b ≫ κ) := by
  change Ideal.Mem _ a (b ≫ κ ≫ (ideal h hb).arrow) ↔ _
  rw [← Category.assoc, mem_ideal]

/-- Proof of Theorem 19.12: `W_x(a) ⇔ ∃b [W_x(b) ∧ ρ(a, b)]`, by (19.6) for the basic open
`z ↦ κa ≪ z`. Each `W_x` is therefore fixed by `r♯`. -/
theorem ideal_extend : ideal h hb ≫ Ideal.extend (approx h hb) = ideal h hb := by
  apply OmegaFunctor.ext
  apply Ideal.ext (basis D κ)
  intro T x a
  change Ideal.Mem _ a (x ≫ (ideal h hb).arrow ≫ (Ideal.extend (approx h hb)).arrow) ↔ _
  rw [← Category.assoc, Ideal.mem_extend, mem_ideal]
  constructor
  · rintro ⟨V, d, hd, c, hc, hac⟩
    rw [← Category.assoc, mem_ideal] at hc
    rw [mem_approx] at hac
    exact (Ideal.wayBelow D).reflect d (by
      simpa only [Category.assoc] using (Ideal.wayBelow D).lower (Ideal.wayBelow_le D hac) hc)
  · intro hax
    refine (hb.wayBelow h hax).map fun V d ⟨c, hac, hcx⟩ => ⟨c, ?_, ?_⟩
    · rw [← Category.assoc, mem_ideal]
      exact hcx
    · rw [mem_approx]
      simpa only [Category.assoc] using hac

/-- Theorem 19.12: refinement, `ρ(a, b) ⇒ a ≤ b`, from `≪ ⊆ ≤`. -/
theorem approx_le_yoneda : approx h hb ≤ Ideal.yoneda (basis D κ) := by
  intro T b
  apply (Ideal.relates_iff ..).mpr
  intro V e a ha
  rw [← Category.assoc, mem_approx] at ha
  rw [← Category.assoc, Ideal.mem_yoneda, OmegaCat.induced_relates]
  exact Ideal.wayBelow_le D ha

/-- Theorem 19.12: interpolation, `r ⋆ r = r`. -/
theorem approx_idempotent : approx h hb ≫ Ideal.extend (approx h hb) = approx h hb := by
  change (D.A.inductionMap κ ≫ ideal h hb) ≫ Ideal.extend (approx h hb) = _
  rw [Category.assoc, ideal_extend]
  rfl

/-- **Theorem 19.12.** `r(b)(a) = ρ(a, b) ⇔ κa ≪ κb` is an approximation idempotent on `B`. -/
abbrev presentation : AbstractBasis ρ where
  B := basis D κ
  r := approx h hb
  le_yoneda := approx_le_yoneda h hb
  idempotent := approx_idempotent h hb

@[simp] theorem presentation_B : (presentation h hb).B = basis D κ := rfl

/-- Theorem 19.12: `ρ(a, b) ⇔ κa ≪ κb`. -/
theorem presentation_approx (a b : Γ ⟶ (basis D κ).carrier) :
    (presentation h hb).Approx a b ↔ (Ideal.wayBelow D).Holds (a ≫ κ) (b ≫ κ) :=
  mem_approx h hb a b

/-- The relation `ρ(a, b) ⇔ κa ≪ κb` on `B × B`, the approximant first. -/
def relation (κ : B ⟶ D.A.carrier) : Subobject (B ⊗ B) :=
  pull (lift (fst _ _ ≫ κ) (snd _ _ ≫ κ)) (Ideal.wayBelow D).relation

theorem presentation_relation : (presentation h hb).relation = relation κ := by
  apply Matrix.eq_of_pairs
  intro T a b
  rw [AbstractBasis.relation_holds, presentation_approx, relation, holds_pull]
  simp only [comp_lift, lift_fst_assoc, lift_snd_assoc]

/-! ### The isomorphism `D ≅ D_r` -/

/-- `x ↦ W_x`, landing in the rounded ideals. -/
def toRounded : D.A ⟶ (presentation h hb).rounded :=
  OmegaCat.inducedLift _ (presentation h hb).locus (ideal h hb)
    (((presentation h hb).factors_locus _).mpr (congrArg OmegaFunctor.arrow (ideal_extend h hb)))

@[reassoc (attr := simp)] theorem toRounded_incl :
    toRounded h hb ≫ (presentation h hb).incl = ideal h hb :=
  OmegaCat.inducedLift_inductionMap ..

/-- Theorem 19.12: `W_x = {b | κb ≪ x}`. -/
theorem mem_toRounded (b : Γ ⟶ (basis D κ).carrier) (x : Γ ⟶ D.A.carrier) :
    (presentation h hb).Mem b (x ≫ (toRounded h hb).arrow) ↔
      (Ideal.wayBelow D).Holds (b ≫ κ) x := by
  have e : (toRounded h hb).arrow ≫ (presentation h hb).locus.arrow = (ideal h hb).arrow :=
    congrArg OmegaFunctor.arrow (toRounded_incl h hb)
  change Ideal.Mem (basis D κ) b ((x ≫ (toRounded h hb).arrow) ≫
    (presentation h hb).locus.arrow) ↔ _
  rw [Category.assoc, e, mem_ideal]

/-- `I ↦ ⋁_{b ∈ I} κb`, the supremum of the lower image of `I` under `κ`. -/
def ofRounded : (presentation h hb).rounded ⟶ D.A :=
  (presentation h hb).incl ≫ Ideal.completionFunctor.map (D.A.inductionMap κ) ≫ D.a

/-- Proof of Theorem 19.12: `x = ⋁_{b ∈ W_x} κb`. Every `κb` with `κb ≪ x` lies below `x`.
Conversely `d ≪ x` gives `b ∈ W_x` with `d ≤ κb` by (19.6) for `z ↦ d ≪ z`, and continuity
gives `x = ⋁ ⇓x`. -/
theorem toRounded_ofRounded : toRounded h hb ≫ ofRounded h hb = 𝟙 D.A := by
  have e : toRounded h hb ≫ ofRounded h hb =
      ideal h hb ≫ Ideal.completionFunctor.map (D.A.inductionMap κ) ≫ D.a := by
    rw [ofRounded, toRounded_incl_assoc]
  rw [e]
  apply OmegaFunctor.eq_of_le_of_le (Ideal.algebra_separated D)
  · intro T x
    have key : D.A.relates (((x ≫ (ideal h hb).arrow) ≫
        (Ideal.completionFunctor.map (D.A.inductionMap κ)).arrow) ≫ D.a.arrow) x := by
      rw [Ideal.algebra_sup_le]
      intro V d p hp
      have hp' : Ideal.Mem D.A p ((d ≫ x ≫ (ideal h hb).arrow) ≫
          (Ideal.completionFunctor.map (D.A.inductionMap κ)).arrow) := by
        simpa only [Category.assoc] using hp
      obtain ⟨V', d', hd', b, hbW, hpb⟩ := (Ideal.mem_lowerImage ..).mp hp'
      apply D.A.reflect d'
      have hbx := (mem_ideal h hb b (d' ≫ d ≫ x)).mp (by simpa only [Category.assoc] using hbW)
      exact D.A.trans hpb (Ideal.wayBelow_le D hbx)
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id,
      Category.assoc] using key
  · intro T x
    have hx : (x ≫ (Ideal.approximation D h.ideal).arrow) ≫ D.a.arrow = x := by
      have hta : (Ideal.approximation D h.ideal).arrow ≫ D.a.arrow = 𝟙 D.A.carrier :=
        congrArg OmegaFunctor.arrow h.reconstruct
      rw [Category.assoc, hta, Category.comp_id]
    have key : D.A.relates ((x ≫ (Ideal.approximation D h.ideal).arrow) ≫ D.a.arrow)
        (((x ≫ (ideal h hb).arrow) ≫
          (Ideal.completionFunctor.map (D.A.inductionMap κ)).arrow) ≫ D.a.arrow) := by
      rw [Ideal.algebra_sup_le]
      intro V d p hp
      rw [← Category.assoc, Ideal.mem_approximation] at hp
      obtain ⟨V', d', hd', b, hpb, hbx⟩ := hb.wayBelow h hp
      apply D.A.reflect d'
      have hbW : Ideal.Mem (basis D κ) b ((d' ≫ d ≫ x) ≫ (ideal h hb).arrow) :=
        (mem_ideal ..).mpr hbx
      have hle := Ideal.le_sup D (Ideal.mem_lowerImage_of_mem (D.A.inductionMap κ) hbW)
      simpa only [Category.assoc] using D.A.trans (Ideal.wayBelow_le D hpb) hle
    rw [hx] at key
    simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id,
      Category.assoc] using key

/-- Proof of Theorem 19.12: `W_{x_I} = I` for `x_I = ⋁_{c ∈ I} κc`. If `b ∈ I`, rounding gives
`c ∈ I` with `κb ≪ κc ≤ x_I`. If `κb ≪ x_I`, the defining test for `≪` gives `c ∈ I` with
`κb ≤ κc`, so `b ≤ c` and `b ∈ I`. -/
theorem ofRounded_toRounded : ofRounded h hb ≫ toRounded h hb = 𝟙 _ := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, toRounded_incl, Category.id_comp]
  apply OmegaFunctor.ext
  apply Ideal.ext (basis D κ)
  intro T I b
  have hl : I ≫ (ofRounded h hb ≫ ideal h hb).arrow = (I ≫ (ofRounded h hb).arrow) ≫
      (ideal h hb).arrow := by
    rw [OmegaFunctor.arrow_comp, Category.assoc]
  have hs : I ≫ (ofRounded h hb).arrow = ((I ≫ (presentation h hb).incl.arrow) ≫
      (Ideal.completionFunctor.map (D.A.inductionMap κ)).arrow) ≫ D.a.arrow := by
    simp only [ofRounded, OmegaFunctor.arrow_comp, Category.assoc]
  rw [hl, mem_ideal, hs]
  constructor
  · intro hw
    have hm := (Ideal.wayBelow_iff D _ _).mp hw (𝟙 T) _ (by rw [Category.id_comp]; exact D.A.refl _)
    rw [Category.id_comp] at hm
    obtain ⟨V, d, hd, c, hc, hbc⟩ := (Ideal.mem_lowerImage ..).mp hm
    apply Ideal.mem_reflect (basis D κ) d
    have hbc' : (basis D κ).relates (d ≫ b) c :=
      (OmegaCat.induced_relates ..).mpr
        (by simpa only [Category.assoc, inductionMap_arrow] using hbc)
    exact Ideal.lower (basis D κ) hbc' (by simpa only [Category.assoc] using hc)
  · intro hI
    obtain ⟨V, d, hd, c, hc, hbc⟩ := ((presentation h hb).mem_iff_rounded I b).mp hI
    rw [presentation_approx] at hbc
    apply (Ideal.wayBelow D).reflect d
    have hc' : Ideal.Mem (basis D κ) c ((d ≫ I) ≫ (presentation h hb).incl.arrow) := hc
    have hle := Ideal.le_sup D (Ideal.mem_lowerImage_of_mem (D.A.inductionMap κ) hc')
    simpa only [Category.assoc] using (Ideal.wayBelow D).upper hbc hle

/-- The Ω-isomorphism `D ≅ D_r` of Theorem 19.12. -/
def omegaIso : D.A ≅ (presentation h hb).rounded where
  hom := toRounded h hb
  inv := ofRounded h hb
  hom_inv_id := toRounded_ofRounded h hb
  inv_hom_id := ofRounded_toRounded h hb

/-- **Theorem 19.12.** `D ≅ D_r` as dcpos, by `x ↦ W_x = {b | κb ≪ x}` and
`I ↦ ⋁_{b∈I} κb`. Inverse order maps preserve all directed suprema. -/
def iso : D ≅ (presentation h hb).completion :=
  Monad.Algebra.isoMk (omegaIso h hb)
    (Ideal.leftAdjoint_preservesSup (D := D) (E := (presentation h hb).completion)
      (OmegaFunctor.isAdjoint_of_iso (omegaIso h hb)))

@[simp] theorem iso_hom_f : (iso h hb).hom.f = toRounded h hb := rfl

@[simp] theorem iso_inv_f : (iso h hb).inv.f = ofRounded h hb := rfl

/-- Proof of Theorem 19.12: the isomorphism sends `κb` to `r(b)`. -/
theorem inductionMap_toRounded :
    D.A.inductionMap κ ≫ toRounded h hb = (presentation h hb).basic := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, toRounded_incl, AbstractBasis.basic_incl]
  rfl

theorem basic_ofRounded : (presentation h hb).basic ≫ ofRounded h hb = D.A.inductionMap κ := by
  rw [← inductionMap_toRounded h hb, Category.assoc, toRounded_ofRounded, Category.comp_id]

/-- Theorem 19.12: `⋁_{b ∈ r(c)} κb = κc`. -/
theorem ofRounded_basic (c : Γ ⟶ (basis D κ).carrier) :
    c ≫ (presentation h hb).basic.arrow ≫ (ofRounded h hb).arrow = c ≫ κ :=
  congrArg (c ≫ ·) (congrArg OmegaFunctor.arrow (basic_ofRounded h hb))

end Reconstruction

/-! ### The effective isomorphism -/

section Effective

variable (D : Ideal.Algebra ρ) {B : C} (κ : B ⟶ D.A.carrier)

/-- The Scott opens of `D` whose traces `b ↦ U(κb)` along `κ` are `Σ`-valued. -/
def obs (σ : Subobject Ω) : Subobject (Upper.obj D.A).carrier :=
  Upper.scottLocus D ⊓ pull (Upper.comap (D.A.inductionMap κ))
    (SemidecidableUpper.uppers σ (basis D κ))

theorem factors_obs_iff (U : Γ ⟶ (Upper.obj D.A).carrier) :
    (obs D κ σ).Factors U ↔ Upper.IsScott D U ∧
      (SemidecidableUpper.uppers σ (basis D κ)).Factors (U ≫ Upper.comap (D.A.inductionMap κ)) := by
  rw [obs, holds_inf, holds_pull, Upper.factors_scottLocus]

/-- The Scott opens with `Σ`-valued traces along `κ` form an observation structure. -/
theorem obs_isObservation (hD : IsDominance ρ σ) : IsObservationStructure σ D.A (obs D κ σ) := by
  have e : globalFamily (obs D κ σ) = globalFamily (Upper.scottLocus D) ⊓
      pull (Upper.comap (D.A.inductionMap κ) ▷ 𝟙_ C)
        (globalFamily (SemidecidableUpper.uppers σ (basis D κ))) := by
    apply Matrix.eq_of_pairs
    intro T U j
    simp only [globalFamily, obs, holds_inf, holds_pull, lift_fst, lift_whiskerRight]
  rw [IsObservationStructure, e]
  exact (Upper.scottLocus_isObservation D).inf
    ((SemidecidableUpper.uppers_isObservation hD (basis D κ)).comap (D.A.inductionMap κ))

/-- Theorem 19.12: `D` equipped with the Scott opens having `Σ`-valued traces along `κ`. -/
def observed (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := D
  obs := obs D κ σ
  isObservation := obs_isObservation D κ hD
  scott _ U hU := ((factors_obs_iff D κ U).mp hU).1

variable {D κ} (h : Ideal.IsContinuous D) (hb : IsScottBasis D κ) (hD : IsDominance ρ σ)

/-- A specified observation of `D_r` restricts along `x ↦ W_x` to a Scott open of `D` with the
same trace. -/
theorem toRounded_preserves {V : Γ ⟶ (Upper.obj (presentation h hb).rounded).carrier}
    (hV : ((presentation h hb).obs σ).Factors V) :
    (obs D κ σ).Factors (V ≫ Upper.comap (toRounded h hb)) := by
  obtain ⟨hs, ht⟩ := ((presentation h hb).factors_obs_iff V).mp hV
  refine (factors_obs_iff D κ _).mpr ⟨hs.invImage (iso h hb).hom, ?_⟩
  rw [Category.assoc, ← Upper.comap_comp, inductionMap_toRounded]
  exact ht

/-- A Scott open of `D` with `Σ`-valued trace along `κ` restricts along `I ↦ ⋁_{b∈I} κb` to a
specified observation of `D_r`. -/
theorem ofRounded_preserves {V : Γ ⟶ (Upper.obj D.A).carrier} (hV : (obs D κ σ).Factors V) :
    ((presentation h hb).obs σ).Factors (V ≫ Upper.comap (ofRounded h hb)) := by
  obtain ⟨hs, ht⟩ := (factors_obs_iff D κ V).mp hV
  refine ((presentation h hb).factors_obs_iff _).mpr ⟨hs.invImage (iso h hb).inv, ?_⟩
  change (SemidecidableUpper.uppers σ (basis D κ)).Factors
    ((V ≫ Upper.comap (ofRounded h hb)) ≫ Upper.comap (presentation h hb).basic)
  rw [Category.assoc, ← Upper.comap_comp, basic_ofRounded]
  exact ht

/-- **Theorem 19.12**, effective clause: with the Scott opens having `Σ`-valued traces along `κ`,
`D ≅ D_r` is an isomorphism of dcpos with observations. -/
def observedIso : observed D κ hD ≅ (presentation h hb).observed hD where
  hom := ⟨(iso h hb).hom, fun _ _ hV => toRounded_preserves h hb hV⟩
  inv := ⟨(iso h hb).inv, fun _ _ hV => ofRounded_preserves h hb hV⟩
  hom_inv_id := ObservedDcpo.hom_ext (toRounded_ofRounded h hb)
  inv_hom_id := ObservedDcpo.hom_ext (ofRounded_toRounded h hb)

/-- **Theorem 19.12**, effective clause: an isomorphism of effective dcpos. -/
def effectiveIso :
    EffectiveDcpo.ofObservedDcpo.obj (observed D κ hD) ≅ (presentation h hb).effective hD :=
  EffectiveDcpo.ofObservedDcpo.mapIso (observedIso h hb hD)

/-- Theorem 19.12: when `B` is overt and `ρ(a, b) ⇔ κa ≪ κb` is `Σ`-classified, the
presentation is effective. -/
theorem presentation_isEffective (hO : Overt ρ σ B) (hc : Admissible ρ σ (relation κ)) :
    (presentation h hb).IsEffective σ where
  overt := hO
  classified := by
    rw [presentation_relation]
    exact hc

/-- The effective basis of Theorem 19.12. -/
def effectiveBasis (hO : Overt ρ σ B) (hc : Admissible ρ σ (relation κ)) :
    EffectiveBasis hD :=
  ⟨presentation h hb, presentation_isEffective h hb hO hc⟩

/-- **Theorem 19.12**, effective clause, in the form stated. If `B` is overt and `ρ` is
`Σ`-classified, `D` with the Scott opens having `Σ`-valued traces along `κ` is isomorphic, as an
effective dcpo, to the effective rounded completion of the effective basis `(B, r)`. -/
def effectiveBasisIso (hO : Overt ρ σ B) (hc : Admissible ρ σ (relation κ)) :
    EffectiveDcpo.ofObservedDcpo.obj (observed D κ hD) ≅
      (EffectiveBasis.toEffective hD).obj (effectiveBasis h hb hD hO hc) :=
  effectiveIso h hb hD

end Effective

end IsScottBasis

end EffectiveDomainTheory
