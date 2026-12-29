import EffectiveDomainTheory.PartialFunctions.Guarded.ComparisonExample

/-!
# Images of admitted ideals over a stage

Let `B` be an object, `s : T → B` and `P` a poset. An admitted ideal `I(t)` of `P`, for `t : T`, and
a map `f(p, t)` over `s`, monotone in `p`, into a poset `Q` of the slice over `B` give the ideal
`{b | ∃ p ∈ I(t). b ≤ f(p, t)}` of `Q` at `s`. It is admitted over `B`, since a semidecidable upper
predicate of `Q` pulls back along `f` to one of `P` (`Slice.exists_stageImage`).

With `B = N × X` this turns an admitted ideal of complete histories into the admitted ideals of the
prefixes at each stage. It is the fact behind "admitted suprema of compatible families are
componentwise" (after Theorem 36.12).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T B : C} (s : T ⟶ B) {P : OmegaCat ρ} {Q : OmegaCat (rho ρ B)}

/-- `P × T` over `s`. -/
abbrev timesOver (P : OmegaCat ρ) : Over B := Over.mk (snd P.carrier T ≫ s)

variable {s} in
/-- The element `(p, t)` of `P × T` over `s`. -/
abbrev pairOver {V : Over B} (p : V.left ⟶ P.carrier) (e : V ⟶ Over.mk s) : V ⟶ timesOver s P :=
  Over.homMk (lift p e.left) (by
    change lift p e.left ≫ snd _ _ ≫ s = _
    rw [lift_snd_assoc]
    exact Over.w e)

variable {s}

theorem comp_pairOver {U V : Over B} (d : U ⟶ V) (p : V.left ⟶ P.carrier) (e : V ⟶ Over.mk s) :
    d ≫ pairOver p e = pairOver (d.left ≫ p) (d ≫ e) :=
  Over.OverMorphism.ext (comp_lift _ _ _)

/-- `f(p, t)` is monotone in `p`. -/
def MonotoneOver (f : timesOver s P ⟶ Q.carrier) : Prop :=
  ∀ ⦃V : Over B⦄ (e : V ⟶ Over.mk s) (p q : V.left ⟶ P.carrier), P.relates p q →
    Q.relates (pairOver p e ≫ f) (pairOver q e ≫ f)

/-- `{(b, t) | ∃ p ∈ I(t). b ≤ f(p, t)}`. -/
theorem exists_stageFamily (I : T ⟶ ((Admitted.submonad ρ σ).obj P).carrier)
    (f : timesOver s P ⟶ Q.carrier) : ∃ F : Subobject (Q.carrier ⊗ Over.mk s),
      ∀ ⦃V : Over B⦄ (b : V ⟶ Q.carrier) (e : V ⟶ Over.mk s), F.Factors (lift b e) ↔
        Locally V (fun U d => ∃ p : U.left ⟶ P.carrier,
          (Admitted.submonad ρ σ).Mem P p ((d ≫ e).left ≫ I) ∧
            Q.relates (d ≫ b) (pairOver p (d ≫ e) ≫ f)) := by
  let X : Over B := Q.carrier ⊗ Over.mk s
  let A : Over B := Over.mk (snd P.carrier X.left ≫ X.hom)
  let a : A ⟶ X := Over.homMk (snd P.carrier X.left) rfl
  let k : A ⟶ timesOver s P := pairOver (fst P.carrier X.left) (a ≫ snd _ _)
  let G : Subobject A := pull (lift (a ≫ fst _ _) (k ≫ f)) Q.matrix
  let M : Subobject (P.carrier ⊗ X.left) := pull (lift (fst _ _) (snd _ _ ≫ (snd Q.carrier
    (Over.mk s)).left ≫ I ≫ ((Admitted.submonad ρ σ).locus P).arrow)) (Ideal.family P)
  refine ⟨raise (existsOn P.carrier (M ⊓ lower G)), fun V b e => ?_⟩
  rw [factors_raise, holds_existsOn]
  refine (locally_left (W := V) (Φ := fun U d => ∃ p : U ⟶ P.carrier,
    (M ⊓ lower G).Factors (lift p (d ≫ (lift b e).left)))).symm.trans ?_
  have key : ∀ ⦃U : Over B⦄ (d : U ⟶ V) (p : U.left ⟶ P.carrier),
      (M ⊓ lower G).Factors (lift p (d.left ≫ (lift b e).left)) ↔
        (Admitted.submonad ρ σ).Mem P p ((d ≫ e).left ≫ I) ∧
          Q.relates (d ≫ b) (pairOver p (d ≫ e) ≫ f) := by
    intro U d p
    let g : U ⟶ A := Over.homMk (lift p (d.left ≫ (lift b e).left)) (by
      change lift p _ ≫ snd _ _ ≫ X.hom = _
      rw [lift_snd_assoc]
      exact Over.w (d ≫ lift b e))
    have ga : g ≫ a = d ≫ lift b e := Over.OverMorphism.ext (lift_snd _ _)
    have gk : g ≫ k = pairOver p (d ≫ e) := by
      refine (comp_pairOver _ _ _).trans ?_
      have e₁ : g.left ≫ fst P.carrier X.left = p := lift_fst _ _
      have e₂ : g ≫ a ≫ snd _ _ = d ≫ e := by rw [← Category.assoc, ga, Category.assoc, lift_snd]
      rw [e₁, e₂]
    rw [holds_inf]
    refine and_congr ?_ ?_
    · rw [holds_pull, comp_lift, lift_fst, lift_snd_assoc]
      have e₃ : (d.left ≫ (lift b e).left) ≫ (snd Q.carrier (Over.mk s)).left = (d ≫ e).left := by
        rw [← Over.comp_left, ← Over.comp_left, Category.assoc, lift_snd]
      rw [← Category.assoc, e₃]
      unfold IdealSubmonad.Mem
      rw [Category.assoc]
    · refine (factors_lower G g).trans ?_
      rw [holds_pull, comp_lift, ← Category.assoc, ga, ← Category.assoc, gk, Category.assoc,
        lift_fst]
  exact ⟨fun h => h.map fun U d ⟨p, hp⟩ => ⟨p, (key d p).mp hp⟩,
    fun h => h.map fun U d ⟨p, hp⟩ => ⟨p, (key d p).mpr hp⟩⟩

/-- **The image of an admitted ideal over a stage is an admitted ideal.** -/
theorem exists_stageImage (I : T ⟶ ((Admitted.submonad ρ σ).obj P).carrier)
    {f : timesOver s P ⟶ Q.carrier} (hf : MonotoneOver f) :
    ∃ J : Over.mk s ⟶ ((JSigma ρ σ B).obj Q).carrier,
      ∀ ⦃V : Over B⦄ (e : V ⟶ Over.mk s) (b : V ⟶ Q.carrier), (JSigma ρ σ B).Mem Q b (e ≫ J) ↔
        Locally V (fun U d => ∃ p : U.left ⟶ P.carrier,
          (Admitted.submonad ρ σ).Mem P p ((d ≫ e).left ≫ I) ∧
            Q.relates (d ≫ b) (pairOver p (d ≫ e) ≫ f)) := by
  obtain ⟨F, hF⟩ := exists_stageFamily I f
  have hF' : ∀ ⦃V : Over B⦄ (b : V ⟶ Q.carrier) (e : V ⟶ Over.mk s), Family.Holds F b e ↔
        Locally V (fun U d => ∃ p : U.left ⟶ P.carrier,
          (Admitted.submonad ρ σ).Mem P p ((d ≫ e).left ≫ I) ∧
            Q.relates (d ≫ b) (pairOver p (d ≫ e) ≫ f)) := hF
  have hmem : ∀ ⦃V : Over B⦄ (e : V ⟶ Over.mk s) (p : V.left ⟶ P.carrier),
      (Admitted.submonad ρ σ).Mem P p (e.left ≫ I) → Family.Holds F (pairOver p e ≫ f) e :=
    fun V e p hp => (hF' _ _).mpr (Locally.here ⟨p, by rwa [Category.id_comp], by
      rw [Category.id_comp, Category.id_comp]
      exact Q.refl _⟩)
  have hI : Ideal.IsIdeal Q F := by
    refine ⟨fun {V} e {b b'} h hb => ?_, fun {V} e => ?_, fun {V} e {b b'} hb hb' => ?_⟩
    · rw [hF'] at hb ⊢
      exact hb.map fun U d ⟨p, hp, k⟩ => ⟨p, hp, Q.trans (Q.reindex d h) k⟩
    · have k := Ideal.inhabited P (e.left ≫ I ≫ ((Admitted.submonad ρ σ).locus P).arrow)
      refine ((locally_left (W := V) (Φ := fun U d => ∃ p : U ⟶ P.carrier,
        Ideal.Mem P p (d ≫ e.left ≫ I ≫ ((Admitted.submonad ρ σ).locus P).arrow))).mpr k).map
          fun U d ⟨p, hp⟩ => ⟨_, hmem (d ≫ e) p ?_⟩
      unfold IdealSubmonad.Mem
      simpa only [Category.assoc, Over.comp_left] using hp
    · refine ((hF' _ _).mp hb).bind fun U d ⟨p, hp, k⟩ => ?_
      have hb₁ : Family.Holds F (d ≫ b') (d ≫ e) := Family.reindex d hb'
      refine ((hF' _ _).mp hb₁).bind fun U' d' ⟨p', hp', k'⟩ => ?_
      have hp₁ : Ideal.Mem P (d'.left ≫ p)
          (((d' ≫ d ≫ e).left ≫ I) ≫ ((Admitted.submonad ρ σ).locus P).arrow) := by
        have h := Ideal.mem_reindex P hp d'.left
        simpa only [Category.assoc, Over.comp_left] using h
      have h := Ideal.directed P hp₁ hp'
      refine ((locally_left (W := U') (Φ := fun U₂ c => ∃ z : U₂ ⟶ P.carrier,
        Ideal.Mem P z (c ≫ ((d' ≫ d ≫ e).left ≫ I) ≫ ((Admitted.submonad ρ σ).locus P).arrow) ∧
          P.relates (c ≫ d'.left ≫ p) z ∧ P.relates (c ≫ p') z)).mpr h).map
            fun U₂ c ⟨z, hz, h₁, h₂⟩ => ?_
      refine ⟨pairOver z (c ≫ d' ≫ d ≫ e) ≫ f, ?_, ?_, ?_⟩
      · have k₁ := hmem (c ≫ d' ≫ d ≫ e) z (by
          unfold IdealSubmonad.Mem
          simpa only [Category.assoc, Over.comp_left] using hz)
        simpa only [Category.assoc] using k₁
      · have k₁ := Q.reindex (c ≫ d') k
        have k₂ := hf (c ≫ d' ≫ d ≫ e) (c.left ≫ d'.left ≫ p) z h₁
        rw [← Category.assoc (c ≫ d'), ← Category.assoc (c ≫ d') (pairOver _ _),
          comp_pairOver] at k₁
        simp only [Category.assoc, Over.comp_left] at k₁ k₂ ⊢
        exact Q.trans k₁ k₂
      · have k₁ := Q.reindex c k'
        have k₂ := hf (c ≫ d' ≫ d ≫ e) (c.left ≫ p') z h₂
        rw [← Category.assoc c (pairOver _ _), comp_pairOver] at k₁
        simp only [Category.assoc] at k₁ k₂ ⊢
        exact Q.trans k₁ k₂
  have hadm : ((JSigma ρ σ B).locus Q).Factors (Ideal.encode Q F hI) := by
    refine (Admitted.factors_iff_rel (sigma σ B) _).mpr fun V e F₂ hF₂ hu => ?_
    let pr : Over.mk (snd P.carrier V.left ≫ V.hom) ⟶ V := over (snd P.carrier V.left)
    let m : Over.mk (snd P.carrier V.left ≫ V.hom) ⟶ Q.carrier ⊗ V :=
      lift (pairOver (fst P.carrier V.left) (pr ≫ e) ≫ f) pr
    let G : Subobject (P.carrier ⊗ V.left) := pull m.left (lower F₂)
    have hG : Admissible ρ σ G := admissible_pullback ρ σ _ ((Slice.admissible_iff _).mp hF₂)
    have hGf : ∀ ⦃U : Over B⦄ (d : U ⟶ V) (p : U.left ⟶ P.carrier),
        G.Factors (lift p d.left) ↔ F₂.Factors (lift (pairOver p (d ≫ e) ≫ f) d) := by
      intro U d p
      let g : U ⟶ Over.mk (snd P.carrier V.left ≫ V.hom) := Over.homMk (lift p d.left) (by
        change lift p d.left ≫ snd _ _ ≫ V.hom = _
        rw [lift_snd_assoc]
        exact Over.w d)
      have g₁ : g ≫ pr = d := Over.OverMorphism.ext (lift_snd _ _)
      have g₂ : g.left ≫ fst P.carrier V.left = p := lift_fst _ _
      have g₃ : g ≫ m = lift (pairOver p (d ≫ e) ≫ f) d := by
        rw [comp_lift, g₁, ← Category.assoc, comp_pairOver, g₂, ← Category.assoc, g₁]
      rw [← g₃]
      exact (holds_pull _ _ _).trans (factors_lower F₂ (g ≫ m))
    have hGu : SemidecidableUpper.IsUpperRel (P := P) G := by
      intro U j p q hpq hp
      have hp' := (hGf (over j) p).mp hp
      exact (hGf (over j) q).mpr (hu (over j) _ _ (hf (over j ≫ e) p q hpq) hp')
    have h₁ := (Admitted.factors_iff_rel σ (I ≫ ((Admitted.submonad ρ σ).locus P).arrow)).mp
      ((Admitted.submonad ρ σ).factors P I) e.left G hG hGu
    rw [Slice.admissible_iff]
    refine (congrArg (Admissible ρ σ) (eq_of_holds fun U g => ?_)).mpr h₁
    rw [factors_lower_iff, holds_existsOn, holds_existsOn]
    refine Iff.trans ?_ (locally_left (W := Over.mk (g ≫ V.hom)) (Φ := fun U' d =>
      ∃ p : U' ⟶ P.carrier, (Family.changeParam (Ideal.family P)
        (e.left ≫ I ≫ ((Admitted.submonad ρ σ).locus P).arrow) ⊓ G).Factors (lift p (d ≫ g))))
    constructor
    · refine fun h => h.bind fun U₁ d ⟨b, hb⟩ => ?_
      rw [holds_inf] at hb
      have hb₁ := (Family.holds_changeParam _ _ _ _).mp hb.1
      rw [← Category.assoc] at hb₁
      have hb₂ := (hF' _ _).mp ((Ideal.mem_encode Q F hI b ((d ≫ over g) ≫ e)).mp hb₁)
      refine hb₂.map fun U₂ c ⟨p, hp, k⟩ => ⟨p, (holds_inf _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine (Family.holds_changeParam _ _ _ _).mpr ?_
        unfold IdealSubmonad.Mem at hp
        simpa only [Category.assoc, Over.comp_left, over_left] using hp
      · have e₁ : (c ≫ d).left ≫ g = (c ≫ d ≫ over g).left := by
          simp only [Category.assoc, Over.comp_left, over_left]
        rw [e₁]
        refine (hGf (c ≫ d ≫ over g) p).mpr ?_
        have h₂ := holds_precomp hb.2 c
        rw [comp_lift] at h₂
        have k₂ := hu _ _ _ k h₂
        simpa only [Category.assoc] using k₂
    · refine fun h => h.map fun U₁ d ⟨p, hp⟩ => ?_
      rw [holds_inf] at hp
      have hp₁ := (Family.holds_changeParam _ _ _ _).mp hp.1
      refine ⟨pairOver p ((d ≫ over g) ≫ e) ≫ f, (holds_inf _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine (Family.holds_changeParam _ _ _ _).mpr ?_
        rw [← Category.assoc]
        refine (Ideal.mem_encode Q F hI _ ((d ≫ over g) ≫ e)).mpr (hmem _ p ?_)
        unfold IdealSubmonad.Mem
        have hp₂ : Ideal.Mem P p ((d.left ≫ g) ≫ e.left ≫ I ≫
          ((Admitted.submonad ρ σ).locus P).arrow) := hp₁
        simpa only [Category.assoc, Over.comp_left, over_left] using hp₂
      · exact (hGf (d ≫ over g) p).mp hp.2
  refine ⟨(JSigma ρ σ B).restrict _ hadm, fun V e b => ?_⟩
  unfold IdealSubmonad.Mem
  rw [Category.assoc, IdealSubmonad.restrict_arrow, Ideal.mem_encode, hF']

end EffectiveDomainTheory.Slice
