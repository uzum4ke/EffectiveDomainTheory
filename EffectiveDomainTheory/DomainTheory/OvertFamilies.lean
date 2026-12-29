import EffectiveDomainTheory.Semidecidability.Overtness
import EffectiveDomainTheory.OrderTheory.FrameHomomorphisms

/-!
# Overt subfamilies (§13)

A subfamily `S ↪ X × Γ` in context `Γ` is overt when its projection to `Γ` is
relatively overt: existential quantification over the members of `S` preserves
Σ-valued predicates, in every base change. §13 expresses the same
condition by a bounded formula on the power object,

  `OvertΣ(S) :⇔ ∀ V ∈ P(X). (∀ x ∈ S. [x ∈ V] ∈ Σ) ⇒ [∃ x ∈ S. x ∈ V] ∈ Σ`,

so that quantification over overt subfamilies is internal. We construct that
subobject of `P(X)` and prove that its generalized elements are exactly the overt
families. The factorization through Σ is unique; no representative of a
semidecision is chosen. The image of an overt family is overt (the regular-image
argument of Lemma 6.1), which gives the equivalence with overt-indexed families.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {A B K X Y Z Γ Δ T : C}

/-- Relative overtness is stable under base change. -/
theorem RelativelyOvert.of_isPullback {P : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (hf : RelativelyOvert ρ σ f) : RelativelyOvert ρ σ b := by
  intro _ _ _ _ _ sq'
  exact hf (sq'.paste_horiz sq)

theorem RelativelyOvert.preservesSemidecidable {f : X ⟶ Y} (h : RelativelyOvert ρ σ f) :
    PreservesSemidecidable ρ σ f :=
  h IsPullback.of_id_fst

/-- Relative overtness descends along a regular epimorphism over the base. -/
theorem RelativelyOvert.of_cover (q : X ⟶ Y) [IsRegularEpi q] {f : Y ⟶ Z}
    (h : RelativelyOvert ρ σ (q ≫ f)) : RelativelyOvert ρ σ f := by
  intro _ _ a b _ sq P hP
  have top := IsPullback.of_hasPullback q a
  have : IsRegularEpi (pullback.snd q a) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback top
      (show IsRegularEpi q from inferInstance)
  have hb := h (top.paste_vert sq) _ (admissible_pullback ρ σ (pullback.snd q a) hP)
  rwa [Subobject.exists_comp, exists_pullback_cover] at hb

/-- `[φ] ∈ Σ`: the truth value of `φ` factors through the dominance. -/
abbrev inSigma (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (φ : Subobject K) :
    Subobject K :=
  pull (ρ.homEquiv.symm φ) σ

theorem inSigma_factors (φ : Subobject K) (k : T ⟶ K) :
    (inSigma ρ σ φ).Factors k ↔ Admissible ρ σ (pull k φ) := by
  rw [holds_pull, admissible_iff_factor, factors_iff_arrow]
  have e : ρ.homEquiv.symm (pull k φ) = k ≫ ρ.homEquiv.symm φ := by
    apply ρ.homEquiv.symm_apply_eq.mpr
    exact ((ρ.homEquiv_comp k (ρ.homEquiv.symm φ)).trans
      (congrArg (Subobject.pullback k).obj (ρ.homEquiv.apply_symm_apply φ))).symm
  exact exists_congr fun f => by rw [e]

variable [CartesianMonoidalCategory C]

/-- A subfamily of `A` in context `Γ` is overt when quantification over its members
preserves Σ-valued predicates in every base change. -/
abbrev OvertFamily (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)
    (S : Subobject (A ⊗ Γ)) : Prop :=
  RelativelyOvert ρ σ (S.arrow ≫ snd A Γ)

/-- The substitution square of a represented family. -/
theorem changeParam_isPullback (S : Subobject (A ⊗ Γ)) (g : Δ ⟶ Γ) :
    IsPullback (Subobject.pullbackπ (A ◁ g) S) ((Family.changeParam S g).arrow ≫ snd A Δ)
      (S.arrow ≫ snd A Γ) g :=
  (Subobject.isPullback (A ◁ g) S).paste_vert (projection_pullback A g)

/-- Overt subfamilies are stable under substitution of the parameter. -/
theorem OvertFamily.changeParam {S : Subobject (A ⊗ Γ)} (h : OvertFamily ρ σ S) (g : Δ ⟶ Γ) :
    OvertFamily ρ σ (Family.changeParam S g) :=
  RelativelyOvert.of_isPullback (changeParam_isPullback S g) h

/-- The image of an overt subfamily is overt (the regular-image argument of Lemma 6.1). -/
theorem OvertFamily.image (f : A ⟶ B) {S : Subobject (A ⊗ Γ)} (h : OvertFamily ρ σ S) :
    OvertFamily ρ σ (Family.image f S) := by
  unfold OvertFamily Family.image
  rw [Subobject.exists_eq_imageSubobject]
  have : IsRegularEpi (factorThruImageSubobject (S.arrow ≫ f ▷ Γ)) := by
    unfold factorThruImageSubobject
    infer_instance
  apply RelativelyOvert.of_cover (factorThruImageSubobject (S.arrow ≫ f ▷ Γ))
  have e : factorThruImageSubobject (S.arrow ≫ f ▷ Γ) ≫
      (imageSubobject (S.arrow ≫ f ▷ Γ)).arrow ≫ snd B Γ = S.arrow ≫ snd A Γ := by
    rw [← Category.assoc, imageSubobject_arrow_comp, Category.assoc, whiskerRight_snd]
  rw [e]
  exact h

variable [MonoidalClosed C]

section Locus

variable (ρ σ)

private abbrev member (X : C) (f : Power (Ω := Ω) X ⊗ Power (Ω := Ω) X ⟶ Power (Ω := Ω) X) :
    Subobject (X ⊗ (Power (Ω := Ω) X ⊗ Power (Ω := Ω) X)) :=
  Family.changeParam (Family.universal ρ X) f

/-- The bounded formula `OvertΣ(S)` of §13, as a subobject of `P(X)`. The
first power-object variable is the bound predicate `V`, the second is `S`. -/
def overtLocus (X : C) : Subobject (Power (Ω := Ω) X) :=
  includesOn ρ (Power (Ω := Ω) X)
    (includesOn ρ X (member ρ X (snd _ _)) (inSigma ρ σ (member ρ X (fst _ _))))
    (inSigma ρ σ (existsOn X (member ρ X (snd _ _) ⊓ member ρ X (fst _ _))))

variable {ρ σ}

theorem holds_family (g : Γ ⟶ Power (Ω := Ω) X) (x : T ⟶ X) (e : T ⟶ Γ) :
    Family.Holds (family ρ g) x e ↔ Family.Holds (Family.universal ρ X) x (e ≫ g) := by
  rw [← Family.universal_at, Family.holds_changeParam]

private theorem member_holds (f : Power (Ω := Ω) X ⊗ Power (Ω := Ω) X ⟶ Power (Ω := Ω) X)
    (x : T ⟶ X) (k : T ⟶ Power (Ω := Ω) X ⊗ Power (Ω := Ω) X) :
    (member ρ X f).Factors (lift x k) ↔ Family.Holds (Family.universal ρ X) x (k ≫ f) :=
  Family.holds_changeParam _ _ _ _

/-- `OvertΣ(S)` unfolded at a generalized element. -/
theorem overtLocus_iff (S : Γ ⟶ Power (Ω := Ω) X) :
    (overtLocus ρ σ X).Factors S ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (V : T ⟶ Power (Ω := Ω) X),
      (∀ ⦃T' : C⦄ (d : T' ⟶ T) (x : T' ⟶ X), Family.Holds (family ρ S) x (d ≫ e) →
        Admissible ρ σ (pull (lift x (d ≫ V)) (Family.universal ρ X))) →
      Admissible ρ σ (existsOn X (family ρ (e ≫ S) ⊓ family ρ V)) := by
  rw [overtLocus, holds_includesOn]
  have hyp {T : C} (e : T ⟶ Γ) (V : T ⟶ Power (Ω := Ω) X) :
      (includesOn ρ X (member ρ X (snd _ _)) (inSigma ρ σ (member ρ X (fst _ _)))).Factors
        (lift V (e ≫ S)) ↔
      (∀ ⦃T' : C⦄ (d : T' ⟶ T) (x : T' ⟶ X), Family.Holds (family ρ S) x (d ≫ e) →
        Admissible ρ σ (pull (lift x (d ≫ V)) (Family.universal ρ X))) := by
    rw [holds_includesOn]
    refine forall_congr' fun T' => forall_congr' fun d => forall_congr' fun x => ?_
    rw [member_holds, inSigma_factors, holds_family]
    have hp : pull (lift x (d ≫ lift V (e ≫ S))) (member ρ X (fst _ _)) =
        pull (lift x (d ≫ V)) (Family.universal ρ X) := by
      rw [member, Family.changeParam, pull, pull, ← Subobject.pullback_comp]
      congr 2
      simp
    rw [hp]
    simp only [comp_lift, lift_snd, Category.assoc]
  have concl {T : C} (e : T ⟶ Γ) (V : T ⟶ Power (Ω := Ω) X) :
      pull (lift V (e ≫ S)) (existsOn X (member ρ X (snd _ _) ⊓ member ρ X (fst _ _))) =
        existsOn X (family ρ (e ≫ S) ⊓ family ρ V) := by
    apply eq_of_holds
    intro W t
    rw [holds_pull, holds_existsOn, holds_existsOn]
    have pt {W' : C} (d : W' ⟶ W) (a : W' ⟶ X) :
        (member ρ X (snd _ _) ⊓ member ρ X (fst _ _)).Factors (lift a (d ≫ t ≫ lift V (e ≫ S))) ↔
          (family ρ (e ≫ S) ⊓ family ρ V).Factors (lift a (d ≫ t)) := by
      rw [holds_inf, holds_inf, member_holds, member_holds]
      change _ ↔ Family.Holds (family ρ (e ≫ S)) a (d ≫ t) ∧ Family.Holds (family ρ V) a (d ≫ t)
      rw [holds_family, holds_family]
      simp only [comp_lift, lift_snd, lift_fst, Category.assoc]
    constructor
    · intro h
      exact h.map fun _ d ⟨a, ha⟩ => ⟨a, (pt d a).mp (by simpa only [Category.assoc] using ha)⟩
    · intro h
      exact h.map fun _ d ⟨a, ha⟩ => ⟨a, by simpa only [Category.assoc] using (pt d a).mpr ha⟩
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun V => ?_
  rw [hyp, inSigma_factors, concl]

/-- §13: the internal formula `OvertΣ` classifies exactly the overt subfamilies. -/
theorem factors_overtLocus_iff (S : Γ ⟶ Power (Ω := Ω) X) :
    (overtLocus ρ σ X).Factors S ↔ OvertFamily ρ σ (family ρ S) := by
  rw [overtLocus_iff]
  set F := family ρ S with hF
  constructor
  · intro h U' V' a b g sq Q hQ
    let m : U' ⟶ X ⊗ V' := lift (a ≫ F.arrow ≫ fst X Γ) b
    have hm : Mono m := ⟨fun {W} t₁ t₂ ht => by
      have hb : t₁ ≫ b = t₂ ≫ b := by simpa [m] using congrArg (· ≫ snd X V') ht
      have hx : t₁ ≫ a ≫ F.arrow ≫ fst X Γ = t₂ ≫ a ≫ F.arrow ≫ fst X Γ := by
        simpa [m] using congrArg (· ≫ fst X V') ht
      have hs : t₁ ≫ a ≫ F.arrow ≫ snd X Γ = t₂ ≫ a ≫ F.arrow ≫ snd X Γ := by
        rw [sq.w]
        simp only [← Category.assoc, hb]
      have ha : t₁ ≫ a = t₂ ≫ a := by
        apply (cancel_mono F.arrow).mp
        apply CartesianMonoidalCategory.hom_ext <;> simpa only [Category.assoc]
      exact sq.hom_ext ha hb⟩
    let Q' := (Subobject.«exists» m).obj Q
    have hQ' {W : C} (y : W ⟶ U') : Q'.Factors (y ≫ m) ↔ Q.Factors y := by
      rw [holds_exists]
      constructor
      · rintro ⟨_, d, _, z, hz, hQz⟩
        have hz' := (cancel_mono m).mp (hz.trans (Category.assoc ..).symm)
        exact holds_of_cover d (by rwa [hz'] at hQz)
      · intro hy
        exact Locally.here ⟨y, by rw [Category.id_comp], hy⟩
    have hm' {W : C} (y : W ⟶ U') : y ≫ m = lift (y ≫ a ≫ F.arrow ≫ fst X Γ) (y ≫ b) := by
      simp [m]
    have key := h g (classify ρ Q') (fun T' d x hx => by
      obtain ⟨u₀, hu₀⟩ := (factors_iff_arrow ..).mp hx
      have w : u₀ ≫ F.arrow ≫ snd X Γ = d ≫ g := by
        rw [← Category.assoc, hu₀, lift_snd]
      let u := sq.lift u₀ d w
      have hu : u ≫ m = lift x d := by
        rw [hm', sq.lift_snd, ← Category.assoc, ← Category.assoc, sq.lift_fst,
          hu₀, lift_fst]
      have hp : pull (lift x (d ≫ classify ρ Q')) (Family.universal ρ X) = pull u Q := by
        apply eq_of_holds
        intro W t
        rw [holds_pull, holds_pull, ← hQ', Category.assoc, hu]
        simp only [comp_lift]
        have hc := holds_family (ρ := ρ) (classify ρ Q') (t ≫ x) (t ≫ d)
        rw [family_classify, Category.assoc] at hc
        exact hc.symm
      rw [hp]
      exact admissible_pullback ρ σ u hQ)
    have he : existsOn X (family ρ (g ≫ S) ⊓ family ρ (classify ρ Q')) =
        (Subobject.«exists» b).obj Q := by
      apply eq_of_holds
      intro W t
      rw [holds_existsOn, holds_exists, family_classify, family_substitute]
      constructor
      · intro hl
        refine hl.bind fun _ d ⟨x, hx⟩ => ?_
        rw [holds_inf] at hx
        obtain ⟨W', d', hd', y, hy, hQy⟩ := (holds_exists ..).mp hx.2
        refine ⟨W', d', hd', y, ?_, hQy⟩
        simpa [m, Category.assoc] using congrArg (· ≫ snd X V') hy
      · intro hr
        refine hr.map fun _ d ⟨y, hy, hQy⟩ => ⟨y ≫ a ≫ F.arrow ≫ fst X Γ, ?_⟩
        rw [holds_inf]
        refine ⟨?_, ?_⟩
        · rw [holds_pull]
          have e : lift (y ≫ a ≫ F.arrow ≫ fst X Γ) (d ≫ t) ≫ (X ◁ g) =
              (y ≫ a) ≫ F.arrow := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp only [Category.assoc, lift_whiskerLeft, lift_snd]
              rw [sq.w, reassoc_of% hy]
          rw [e]
          exact Subobject.factors_comp_arrow _
        · have e : lift (y ≫ a ≫ F.arrow ≫ fst X Γ) (d ≫ t) = y ≫ m := by
            rw [hm', hy]
          rw [e, hQ']
          exact hQy
    rw [← he]
    exact key
  · intro h T e V hyp
    have hF' : OvertFamily ρ σ (family ρ (e ≫ S)) := by
      rw [family_substitute]
      exact h.changeParam e
    let F' := family ρ (e ≫ S)
    let Q : Subobject (F' : C) := pull F'.arrow (family ρ V)
    have hQ : Admissible ρ σ Q := by
      have hx := hyp (F'.arrow ≫ snd X T) (F'.arrow ≫ fst X T) (by
        have hf : ((Subobject.pullback (X ◁ e)).obj F).Factors F'.arrow := by
          rw [hF, ← family_substitute]
          exact Subobject.factors_self _
        rw [holds_pull] at hf
        change F.Factors _
        convert hf using 1
        apply CartesianMonoidalCategory.hom_ext <;> simp)
      have hp : pull (lift (F'.arrow ≫ fst X T) ((F'.arrow ≫ snd X T) ≫ V))
          (Family.universal ρ X) = Q := by
        apply eq_of_holds
        intro W t
        rw [holds_pull, holds_pull]
        have e₁ : t ≫ F'.arrow = lift (t ≫ F'.arrow ≫ fst X T) (t ≫ F'.arrow ≫ snd X T) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [e₁]
        refine Iff.trans ?_ (holds_family (ρ := ρ) V _ _).symm
        simp only [Family.Holds, comp_lift, Category.assoc]
      rwa [hp] at hx
    have hex := hF'.preservesSemidecidable Q hQ
    have he : (Subobject.«exists» (F'.arrow ≫ snd X T)).obj Q =
        existsOn X (family ρ (e ≫ S) ⊓ family ρ V) := by
      apply eq_of_holds
      intro W t
      rw [holds_existsOn, holds_exists]
      constructor
      · intro hl
        refine hl.map fun _ d ⟨y, hy, hQy⟩ => ⟨y ≫ F'.arrow ≫ fst X T, ?_⟩
        have e : lift (y ≫ F'.arrow ≫ fst X T) (d ≫ t) = y ≫ F'.arrow := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simpa using hy.symm
        rw [holds_inf, e]
        exact ⟨Subobject.factors_comp_arrow y, (holds_pull ..).mp hQy⟩
      · intro hr
        refine hr.map fun _ d ⟨x, hx⟩ => ?_
        rw [holds_inf] at hx
        refine ⟨F'.factorThru _ hx.1, by simp, ?_⟩
        rw [holds_pull, Subobject.factorThru_arrow]
        exact hx.2
    rw [← he]
    exact hex

end Locus

end EffectiveDomainTheory
