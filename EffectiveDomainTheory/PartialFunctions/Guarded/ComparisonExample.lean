import EffectiveDomainTheory.PartialFunctions.Guarded.ShiftedConstants
import EffectiveDomainTheory.DomainTheory.EndpointIdeals

/-!
# The two monads differ on `▷ΔΣ` (§34.6)

* **If `A₀ = 1`, every ideal of the topos of trees is admitted**; in particular for `A = ▷ΔP`
  (`InverseDiagram.laterConst_admitted`).
* **At stage one, `κ` on `▷ΔP` is the inclusion `J(P) ↪ Idl(P)`**: the ideals at stage one are the
  ideals `K` of `P` (`InverseDiagram.existsUnique_stageOne`), and the one given by `K` lies in the
  image of `κ` exactly when `K` is admitted by `Σ` (`InverseDiagram.exists_kappa_iff`).
* **The ideals `I^p`** with `I^p₀ = 1` and `I^p₁(q) ⇔ (q = ⊥) ∨ p` (`InverseDiagram.pointIdeal`,
  `InverseDiagram.pointIdeal_stageOne`, `InverseDiagram.memAt_pointIdeal`). At `p = ⊥, ⊤` they are
  principal at the endpoints (`InverseDiagram.pointIdeal_bot`, `InverseDiagram.pointIdeal_top`).
* **Stagewise admission of the whole family on `▷ΔΣ` would classify the generic `p : Ω` in `Σ`**
  (`InverseDiagram.eq_top_of_kappa`).
* **A retraction of the internal unit on `▷ΔΣ` gives a map `Ω → Σ` fixing both endpoints**
  (`InverseDiagram.exists_fixing_endpoints`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X Γ : C} {𝒩 : NumeralObject C}

/-- **Admission by classified upper relations**: an ideal is admitted when it meets every
semidecidable upper relation in a semidecidable set of parameters. -/
theorem Admitted.factors_iff_rel (σ : Subobject Ω) {P : OmegaCat ρ}
    (I : Γ ⟶ (Ideal.obj P).carrier) : (Admitted.locus σ P).Factors I ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (F : Subobject (P.carrier ⊗ T)), Admissible ρ σ F →
        SemidecidableUpper.IsUpperRel (P := P) F → Admissible ρ σ
          (existsOn P.carrier (Family.changeParam (Ideal.family P) (e ≫ I) ⊓ F)) := by
  rw [Admitted.factors_iff]
  constructor
  · intro h T e F hF hu
    obtain ⟨u, rfl⟩ := SemidecidableUpper.exists_rel σ F hF hu
    exact (SemidecidableUpper.factors_pairing_iff σ u _).mp (h e u)
  · intro h T e u
    exact (SemidecidableUpper.factors_pairing_iff σ u _).mpr (h e _
      (SemidecidableUpper.admissible_rel σ u) (SemidecidableUpper.isUpperRel_rel σ u))

namespace InverseDiagram

variable [HasFiniteCoproducts C] [∀ S : C, MonoidalClosed (Over S)]

/-! ## Families over stage one -/

section StageOne

variable {P : OmegaCat ρ} (x : T ⟶ X)

variable (𝒩) in
/-- The object `T` over `(1, x)`. -/
abbrev oneOver (x : T ⟶ X) : Over (𝒩.N ⊗ X) := Over.mk (lift (oneAt 𝒩 T) x)

variable {x}

variable (ρ) in
/-- The element of `(▷ΔD)₁` with the value `q`. -/
def oneFamily {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x) (q : V.left ⟶ D) :
    V ⟶ family (shiftConst ρ X 𝒩 D) :=
  Over.homMk (succElement ρ (𝒩.zeroAt V.left) (s.left ≫ x) q) (by
    change succElement ρ _ _ q ≫ lift _ _ = _
    have h := Over.w s
    change s.left ≫ lift (oneAt 𝒩 T) x = V.hom at h
    have h₀ : s.left ≫ oneAt 𝒩 T = 𝒩.zeroAt V.left ≫ 𝒩.succ := comp_oneAt 𝒩 s.left
    rw [comp_lift, succElement_stage, succElement_base, ← h, comp_lift, h₀])

theorem oneFamily_hasVal {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x) (q : V.left ⟶ D) :
    HasVal (ρ := ρ) (oneFamily ρ s q).left q := hasVal_succElement _ _ _

theorem oneFamily_stage {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)
    (a : V ⟶ family (shiftConst ρ X 𝒩 D)) :
    a.left ≫ (shiftConst ρ X 𝒩 D).stage = 𝒩.zeroAt V.left ≫ 𝒩.succ := by
  have h := Over.w s
  change s.left ≫ lift (oneAt 𝒩 T) x = V.hom at h
  rw [family_stage, ← h, Category.assoc, lift_fst]
  exact comp_oneAt 𝒩 s.left

theorem oneFamily_base {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)
    (a : V ⟶ family (shiftConst ρ X 𝒩 D)) :
    a.left ≫ (shiftConst ρ X 𝒩 D).base = s.left ≫ x := by
  have h := Over.w s
  change s.left ≫ lift (oneAt 𝒩 T) x = V.hom at h
  rw [family_base, ← h, Category.assoc, lift_snd]

/-- An element at stage one is given by its value. -/
theorem HasVal.eq_oneFamily {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)
    {a : V ⟶ family (shiftConst ρ X 𝒩 D)} {q : V.left ⟶ D} (h : HasVal (ρ := ρ) a.left q) :
    a = oneFamily ρ s q := by
  refine Over.OverMorphism.ext ((h.eq_succElement (oneFamily_stage s a)).trans ?_)
  rw [oneFamily_base s a]
  rfl

theorem exists_oneFamily {D : C} {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)
    (a : V ⟶ family (shiftConst ρ X 𝒩 D)) : ∃ q : V.left ⟶ D, HasVal (ρ := ρ) a.left q :=
  exists_hasVal (oneFamily_stage s a)

theorem relates_oneFamily {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)
    {a b : V ⟶ family (shiftConst ρ X 𝒩 P.carrier)} {q r : V.left ⟶ P.carrier}
    (ha : HasVal (ρ := ρ) a.left q) (hb : HasVal (ρ := ρ) b.left r) :
    (fibres (laterConst X 𝒩 P)).relates a b ↔ P.relates q r :=
  (fibres_relates (laterConst X 𝒩 P) a b).trans (below_laterConst.trans
    (related_valueRel_succ ha hb ((oneFamily_stage s a).trans (oneFamily_stage s b).symm)
      ((oneFamily_base s a).trans (oneFamily_base s b).symm)))

end StageOne

/-! ## Admission at stage one -/

section Admission

variable {σ : Subobject Ω} {P : OmegaCat ρ} {x : T ⟶ X}

/-- Relations on `(▷ΔP)₁` and on `P` which agree on values. -/
def Agree {V : Over (𝒩.N ⊗ X)} (F : Subobject (family (shiftConst ρ X 𝒩 P.carrier) ⊗ V))
    (G : Subobject (P.carrier ⊗ V.left)) : Prop :=
  ∀ ⦃U : Over (𝒩.N ⊗ X)⦄ (g : U ⟶ V) (a : U ⟶ family (shiftConst ρ X 𝒩 P.carrier))
    (q : U.left ⟶ P.carrier), HasVal (ρ := ρ) a.left q →
      (F.Factors (lift a g) ↔ G.Factors (lift q g.left))

variable {V : Over (𝒩.N ⊗ X)} (s : V ⟶ oneOver 𝒩 x)

include s

/-- Projections of relations which agree have the same semidecidability. -/
theorem Agree.admissible_exists {F : Subobject (family (shiftConst ρ X 𝒩 P.carrier) ⊗ V)}
    {G : Subobject (P.carrier ⊗ V.left)} (h : Agree F G) :
    Admissible (rho ρ (𝒩.N ⊗ X)) (sigma σ (𝒩.N ⊗ X)) (existsOn _ F) ↔
      Admissible ρ σ (existsOn _ G) := by
  have e : lower (existsOn _ F) = existsOn _ G := eq_of_holds fun U g => by
    rw [factors_lower_iff, holds_existsOn, holds_existsOn]
    constructor
    · intro k
      refine Slice.locally_left.mp (k.map fun U' d ⟨a, ha⟩ => ?_)
      obtain ⟨q, hq⟩ := exists_oneFamily (d ≫ over g ≫ s) a
      exact ⟨q, (h (d ≫ over g) a q hq).mp ha⟩
    · intro k
      refine (Slice.locally_left (W := Over.mk (g ≫ V.hom)).mpr k).map fun U' d ⟨q, hq⟩ => ?_
      exact ⟨oneFamily ρ (d ≫ over g ≫ s) q,
        (h (d ≫ over g) _ q (oneFamily_hasVal _ q)).mpr hq⟩
  rw [Slice.admissible_iff, e]

/-- Every relation on `(▷ΔP)₁` agrees with one on `P`. -/
theorem exists_agree_base (F : Subobject (family (shiftConst ρ X 𝒩 P.carrier) ⊗ V))
    (hF : Admissible (rho ρ (𝒩.N ⊗ X)) (sigma σ (𝒩.N ⊗ X)) F) :
    ∃ G : Subobject (P.carrier ⊗ V.left), Admissible ρ σ G ∧ Agree F G := by
  let pr : Over.mk (snd P.carrier V.left ≫ V.hom) ⟶ V := over (snd P.carrier V.left)
  let a₀ : Over.mk (snd P.carrier V.left ≫ V.hom) ⟶ family (shiftConst ρ X 𝒩 P.carrier) :=
    oneFamily ρ (pr ≫ s) (fst P.carrier V.left)
  let m := (lift a₀ pr).left
  refine ⟨pull m (lower F), admissible_pullback ρ σ _ ((Slice.admissible_iff _).mp hF),
    fun U g a q hq => ?_⟩
  let k : U ⟶ Over.mk (snd P.carrier V.left ≫ V.hom) := Over.homMk (lift q g.left) (by
    change lift q g.left ≫ snd _ _ ≫ V.hom = _
    rw [lift_snd_assoc]
    exact Over.w g)
  have e₁ : k ≫ pr = g := Over.OverMorphism.ext (lift_snd _ _)
  have e₂ : k ≫ a₀ = a := by
    refine Eq.trans ?_ (hq.eq_oneFamily (g ≫ s)).symm
    refine HasVal.eq_oneFamily (g ≫ s) ?_
    have h := (oneFamily_hasVal (ρ := ρ) (pr ≫ s) (fst P.carrier V.left)).comp k.left
    have hk : k.left ≫ fst P.carrier V.left = q := lift_fst _ _
    rw [hk] at h
    exact h
  have e : k ≫ lift a₀ pr = lift a g := by rw [comp_lift, e₁, e₂]
  rw [holds_pull, ← e]
  exact (factors_lower F (k ≫ lift a₀ pr)).symm

/-- Every relation on `P` agrees with one on `(▷ΔP)₁`. -/
theorem exists_agree_slice (G : Subobject (P.carrier ⊗ V.left)) (hG : Admissible ρ σ G) :
    ∃ F : Subobject (family (shiftConst ρ X 𝒩 P.carrier) ⊗ V),
      Admissible (rho ρ (𝒩.N ⊗ X)) (sigma σ (𝒩.N ⊗ X)) F ∧ Agree F G := by
  let W := family (shiftConst ρ X 𝒩 P.carrier) ⊗ V
  let a₀ : W ⟶ family (shiftConst ρ X 𝒩 P.carrier) := fst _ _
  let pr : W ⟶ V := snd _ _
  obtain ⟨q₀, hq₀⟩ := exists_oneFamily (pr ≫ s) a₀
  refine ⟨raise (pull (lift q₀ pr.left) G), (Slice.admissible_iff _).mpr ?_,
    fun U g a q hq => ?_⟩
  · rw [lower_raise]
    exact admissible_pullback ρ σ _ hG
  · rw [factors_raise, holds_pull, comp_lift]
    have e₁ : (lift a g).left ≫ pr.left = g.left := by
      rw [← Over.comp_left, lift_snd]
    have e₂ : (lift a g).left ≫ q₀ = q := by
      refine (hq₀.comp (lift a g).left).unique ?_
      rw [← Over.comp_left, lift_fst]
      exact hq
    rw [e₁, e₂]

variable {F : Subobject (family (shiftConst ρ X 𝒩 P.carrier) ⊗ V)}
  {G : Subobject (P.carrier ⊗ V.left)}

theorem Agree.upper_base (h : Agree F G)
    (hF : SemidecidableUpper.IsUpperRel (P := fibres (laterConst X 𝒩 P)) F) :
    SemidecidableUpper.IsUpperRel (P := P) G := by
  intro U j p q hpq hp
  have hp' := oneFamily_hasVal (ρ := ρ) (over j ≫ s) p
  have hq' := oneFamily_hasVal (ρ := ρ) (over j ≫ s) q
  exact (h (over j) _ q hq').mp (hF (over j) _ _ ((relates_oneFamily (over j ≫ s) hp' hq').mpr hpq)
    ((h (over j) _ p hp').mpr hp))

theorem Agree.upper_slice (h : Agree F G) (hG : SemidecidableUpper.IsUpperRel (P := P) G) :
    SemidecidableUpper.IsUpperRel (P := fibres (laterConst X 𝒩 P)) F := by
  intro U j a b hab ha
  obtain ⟨p, hp⟩ := exists_oneFamily (j ≫ s) a
  obtain ⟨q, hq⟩ := exists_oneFamily (j ≫ s) b
  exact (h j b q hq).mpr (hG j.left p q ((relates_oneFamily (j ≫ s) hp hq).mp hab)
    ((h j a p hp).mp ha))

omit s

/-- **Admission of an ideal of `(▷ΔP)₁` is admission of the corresponding ideal of `P`.** -/
theorem factors_locus_stageOne (K : T ⟶ (Ideal.obj P).carrier)
    (L : oneOver 𝒩 x ⟶ (Ideal.obj (fibres (laterConst X 𝒩 P))).carrier)
    (h : ∀ ⦃U : Over (𝒩.N ⊗ X)⦄ (g : U ⟶ oneOver 𝒩 x)
      (a : U ⟶ family (shiftConst ρ X 𝒩 P.carrier)) (q : U.left ⟶ P.carrier),
      HasVal (ρ := ρ) a.left q →
        (Ideal.Mem (fibres (laterConst X 𝒩 P)) a (g ≫ L) ↔ Ideal.Mem P q (g.left ≫ K))) :
    ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres (laterConst X 𝒩 P))).Factors L ↔
      (Admitted.locus σ P).Factors K := by
  -- the relations given by the two ideals agree
  have hI : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (s : V ⟶ oneOver 𝒩 x) (F G), Agree (P := P) (V := V) F G →
      Agree (Family.changeParam (Ideal.family (fibres (laterConst X 𝒩 P))) (s ≫ L) ⊓ F)
        (Family.changeParam (Ideal.family P) (s.left ≫ K) ⊓ G) := fun V s F G hFG U g a q hq => by
    rw [holds_inf, holds_inf]
    refine and_congr ?_ (hFG g a q hq)
    refine (Family.holds_changeParam _ _ _ _).trans
      (Iff.trans ?_ (Family.holds_changeParam _ _ _ _).symm)
    have k := h (g ≫ s) a q hq
    rw [Category.assoc, Over.comp_left, Category.assoc] at k
    exact k
  refine (Admitted.factors_iff_rel (sigma σ (𝒩.N ⊗ X)) L).trans
    (Iff.trans ?_ (Admitted.factors_iff_rel σ K).symm)
  constructor
  · intro k S e G hG hu
    let s : Over.mk (e ≫ (oneOver 𝒩 x).hom) ⟶ oneOver 𝒩 x := over (X := oneOver 𝒩 x) e
    obtain ⟨F, hF, hFG⟩ := exists_agree_slice s G hG
    exact ((hI s F G hFG).admissible_exists s).mp (k s F hF (hFG.upper_slice s hu))
  · intro k V s F hF hu
    obtain ⟨G, hG, hFG⟩ := exists_agree_base s F hF
    exact ((hI s F G hFG).admissible_exists s).mpr (k s.left G hG (hFG.upper_base s hu))

end Admission

/-! ## The comparison at stage one -/

section Comparison

variable [MonoidalClosed (InverseDiagram 𝒩 X)]
variable {σ : Subobject Ω} {P : OmegaCat ρ}

/-- **Every ideal of `▷ΔP` in the topos of trees is admitted**, since `(▷ΔP)₀` is a point. -/
theorem laterConst_admitted {Γ : InverseDiagram 𝒩 X}
    (I : Γ ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier) :
    ((internalSubmonad X 𝒩 ρ σ).locus (laterConst X 𝒩 P)).Factors I :=
  admitted_of_point (laterConst_zero (P := P)) I

theorem over_oneOver {A : InverseDiagram 𝒩 X} {J : T ⟶ A.total} {x : T ⟶ X}
    (hs : J ≫ A.stage = oneAt 𝒩 T) (hb : J ≫ A.base = x) :
    J ≫ lift A.stage A.base = lift (oneAt 𝒩 T) x := by rw [comp_lift, hs, hb]

/-- Members at stage one, by their values. -/
theorem memAt_stageOne_iff {x : T ⟶ X} (K : T ⟶ (Ideal.obj P).carrier)
    ⦃U : Over (𝒩.N ⊗ X)⦄ (g : U ⟶ oneOver 𝒩 x) (a : U ⟶ family (shiftConst ρ X 𝒩 P.carrier))
    (q : U.left ⟶ P.carrier) (hq : HasVal (ρ := ρ) a.left q) :
    MemAt (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier) a.left (g.left ≫ stageOne 𝒩 P x K) ↔
      Ideal.Mem P q (g.left ≫ K) := by
  rw [comp_stageOne, hq.eq_oneFamily g]
  exact memAt_stageOne _ _ _

/-- **At stage one, `κ` on `▷ΔP` is `J(P) ↪ Idl(P)`**: the ideal given by `K` lies in the image of
`κ` exactly when `K` is admitted. For `P = Σ` this is `J(Σ) ↪ Idl(Σ)`. -/
theorem exists_kappa_iff (x : T ⟶ X) (K : T ⟶ (Ideal.obj P).carrier) :
    (∃ J : T ⟶ (stagedIdeals σ (laterConst X 𝒩 P)).carrier.total,
      J ≫ (kappaIdeal σ (laterConst X 𝒩 P)).arrow = stageOne 𝒩 P x K) ↔
        (Admitted.locus σ P).Factors K := by
  let A := laterConst X 𝒩 P
  constructor
  · rintro ⟨J, hJ⟩
    have hs : J ≫ (stagedIdeals σ A).carrier.stage = oneAt 𝒩 T := by
      rw [← stageOne_stage x K, ← hJ, stage_comp]
    have hb : J ≫ (stagedIdeals σ A).carrier.base = x := by
      rw [← stageOne_base (𝒩 := 𝒩) x K, ← hJ, base_comp]
    let J' : oneOver 𝒩 x ⟶ family (stagedIdeals σ A).carrier :=
      asFamily (A := (stagedIdeals σ A).carrier) J _ (over_oneOver hs hb)
    refine (factors_locus_stageOne K (J' ≫ stagedInclusion σ A) fun U g a q hq => ?_).mp ?_
    · rw [← Category.assoc, mem_stagedInclusion, ← memAt_kappa]
      refine Iff.trans ?_ (memAt_stageOne_iff K g a q hq)
      have k := memAt_comp (kappaIdeal σ A) (𝟙 (Ideal.obj A).carrier) a.left (g.left ≫ J)
      rw [Category.comp_id, Category.assoc, hJ] at k
      exact k
    · rw [stagedInclusion, ← Category.assoc]
      exact Subobject.factors_comp_arrow _
  · intro hK
    let I' : oneOver 𝒩 x ⟶ family (Ideal.obj A).carrier := asFamily (A := (Ideal.obj A).carrier)
      (stageOne 𝒩 P x K) _ (over_oneOver (stageOne_stage x K) (stageOne_base x K))
    have hL := (factors_locus_stageOne (σ := σ) K (I' ≫ stageIdeals (𝟙 (Ideal.obj A).carrier))
      fun U g a q hq => by
        rw [← Category.assoc, mem_stageIdeals]
        exact memAt_stageOne_iff K g a q hq).mpr hK
    obtain ⟨J, hJ⟩ := (factors_iff_arrow _ _).mp hL
    let J' : oneOver 𝒩 x ⟶ family (stagedIdeals σ A).carrier := J ≫ (idealDiagramIso σ A).hom
    have hJ' : J' ≫ stagedInclusion σ A = I' ≫ stageIdeals (𝟙 (Ideal.obj A).carrier) := by
      rw [stagedInclusion, Category.assoc, Iso.hom_inv_id_assoc]
      exact hJ
    have w := Over.w J'
    change J'.left ≫ lift (stagedIdeals σ A).carrier.stage (stagedIdeals σ A).carrier.base =
      lift (oneAt 𝒩 T) x at w
    rw [comp_lift] at w
    have hs : J'.left ≫ (stagedIdeals σ A).carrier.stage = oneAt 𝒩 T := by
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) w
    have hb : J'.left ≫ (stagedIdeals σ A).carrier.base = x := by
      simpa only [lift_snd] using congrArg (· ≫ snd _ _) w
    refine ⟨J'.left, stageOne_ext ?_ (stageOne_stage x K) ?_ fun S e a => ?_⟩
    · rw [Category.assoc, Hom.stage, hs]
    · rw [Category.assoc, Hom.base, hb, stageOne_base]
    · have k := memAt_comp (kappaIdeal σ A) (𝟙 (Ideal.obj A).carrier) a (e ≫ J'.left)
      rw [Category.comp_id, Category.assoc] at k
      rw [← k, memAt_kappa]
      -- both sides hold only for `a` over `(1, e ≫ x)`, where they are membership in the slice
      have key : ∀ (h₁ : a ≫ A.carrier.stage = oneAt 𝒩 S) (h₂ : a ≫ A.carrier.base = e ≫ x),
          InIdeal (σ := σ) a (e ≫ J'.left) ↔
            MemAt (𝟙 (Ideal.obj A).carrier) a (e ≫ stageOne 𝒩 P x K) := fun h₁ h₂ => by
        let g : Over.mk (e ≫ (oneOver 𝒩 x).hom) ⟶ oneOver 𝒩 x := over (X := oneOver 𝒩 x) e
        let a' : Over.mk (e ≫ (oneOver 𝒩 x).hom) ⟶ family A.carrier :=
          asFamily (A := A.carrier) a _ (by
            change _ = e ≫ lift (oneAt 𝒩 T) x
            rw [comp_lift, h₁, h₂, comp_lift, comp_oneAt])
        have l₁ := mem_stagedInclusion a' (g ≫ J')
        have l₂ := mem_stageIdeals (𝟙 (Ideal.obj A).carrier) a' (g ≫ I')
        rw [Category.assoc, hJ', ← Category.assoc] at l₁
        exact l₁.symm.trans l₂
      constructor
      · intro h
        refine (key ?_ ?_).mp h
        · rw [h.stage]
          exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hs).trans (comp_oneAt 𝒩 e))
        · rw [h.base]
          exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) hb)
      · intro h
        refine (key ?_ ?_).mpr h
        · rw [h.stage, Category.assoc, stageOne_stage, comp_oneAt]
        · rw [h.base, Category.assoc, stageOne_base]

end Comparison

/-! ## Constant elements after the shift -/

/-- The element `(k + 1, x, d)` of `ΔD` goes to `(k, x, d)` at the stage `k + 1` of `▷ΔD`. -/
theorem constElement_next {D : C} (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    constElement (k ≫ 𝒩.succ) x d ≫ (next ρ (const X 𝒩 D)).arrow = succElement ρ k x d := by
  refine next_succ ρ (constElement_stage _ _ _) ((const_res _ _ _).mpr ⟨?_, ?_⟩)
  · rw [constElement_stage]
    exact 𝒩.le_succ (𝒩.le_refl k)
  · rw [constElement_base, constElement_val]

theorem succElement_map {D E : C} (f : D ⟶ E) (k : T ⟶ 𝒩.N) (x : T ⟶ X) (d : T ⟶ D) :
    succElement ρ k x d ≫ (laterMap ρ (constMap X 𝒩 f)).arrow = succElement ρ k x (d ≫ f) := by
  refine (((hasVal_succElement k x d).map f).eq_succElement (k := k) ?_).trans ?_
  · rw [stage_comp, succElement_stage]
  · rw [base_comp, succElement_base]

/-! ## The ideals `I^p` -/

section PointIdeals

variable [MonoidalClosed (InverseDiagram 𝒩 X)]
variable {P : OmegaCat ρ} (hP : P.IsSeparated) {b t : 𝟙_ C ⟶ P.carrier}
variable (hb : IsBottom P b) (ht : ∀ ⦃Γ : C⦄ (y : Γ ⟶ P.carrier), P.relates y (toUnit Γ ≫ t))

variable (X 𝒩) in
/-- **The ideals `I^p` of `▷ΔP`**, for the generic constant truth value `p`. -/
def pointIdeal : const X 𝒩 Ω ⟶ (Ideal.obj (laterConst X 𝒩 P)).carrier :=
  next ρ (const X 𝒩 Ω) ≫ laterMap ρ (constMap X 𝒩 (Endpoint.ideal hP hb ht)) ≫ shiftIdeals X 𝒩 P

/-- `I^p` at stage one is the ideal `q = ⊥ ∨ p` of `P`. -/
theorem pointIdeal_stageOne (x : T ⟶ X) (p : T ⟶ Ω) :
    constElement (oneAt 𝒩 T) x p ≫ (pointIdeal X 𝒩 hP hb ht).arrow =
      stageOne 𝒩 P x (p ≫ Endpoint.ideal hP hb ht) := by
  rw [pointIdeal, comp_arrow, comp_arrow, oneAt, ← Category.assoc, constElement_next,
    ← Category.assoc, succElement_map]
  rfl

/-- **`I^p₁(q) ⇔ (q = ⊥) ∨ p`.** -/
theorem memAt_pointIdeal (x : T ⟶ X) (p : T ⟶ Ω) (q : T ⟶ P.carrier) :
    MemAt (pointIdeal X 𝒩 hP hb ht) (succElement ρ (𝒩.zeroAt T) x q)
      (constElement (oneAt 𝒩 T) x p) ↔ (Endpoint.relation P b).Factors (lift q p) := by
  have k := memAt_comp (pointIdeal X 𝒩 hP hb ht) (𝟙 (Ideal.obj (laterConst X 𝒩 P)).carrier)
    (succElement ρ (𝒩.zeroAt T) x q) (constElement (oneAt 𝒩 T) x p)
  rw [Category.comp_id, pointIdeal_stageOne] at k
  exact k.trans ((memAt_stageOne _ _ _).trans (Endpoint.mem_ideal hP hb ht q p))

theorem constMap_pointIdeal {D : C} (f : D ⟶ Ω) (g : D ⟶ P.carrier)
    (h : f ≫ Endpoint.ideal hP hb ht = g ≫ (Ideal.yoneda P).arrow) :
    constMap X 𝒩 f ≫ pointIdeal X 𝒩 hP hb ht =
      (constMap X 𝒩 g ≫ next ρ (const X 𝒩 P.carrier)) ≫
        (Ideal.yoneda (laterConst X 𝒩 P)).arrow := by
  have e : laterMap ρ (constMap X 𝒩 f) ≫ laterMap ρ (constMap X 𝒩 (Endpoint.ideal hP hb ht)) =
      laterMap ρ (constMap X 𝒩 g) ≫ laterMap ρ (constMap X 𝒩 (Ideal.yoneda P).arrow) := by
    have m := (laterFunctor ρ X 𝒩).map_comp (constMap X 𝒩 f)
      (constMap X 𝒩 (Endpoint.ideal hP hb ht))
    have m' := (laterFunctor ρ X 𝒩).map_comp (constMap X 𝒩 g)
      (constMap X 𝒩 (Ideal.yoneda P).arrow)
    have e' : constMap X 𝒩 f ≫ constMap X 𝒩 (Endpoint.ideal hP hb ht) =
        constMap X 𝒩 g ≫ constMap X 𝒩 (Ideal.yoneda P).arrow :=
      (constMap_comp _ _).symm.trans ((congrArg (constMap X 𝒩) h).trans (constMap_comp _ _))
    exact m.symm.trans ((congrArg (laterFunctor ρ X 𝒩).map e').trans m')
  rw [pointIdeal, ← yoneda_shiftIdeals, ← Category.assoc, next_natural, Category.assoc,
    reassoc_of% e, next_natural, Category.assoc]

/-- **`I^⊥` is principal at `⊥`.** -/
theorem pointIdeal_bot : constMap X 𝒩 (Truth.bot ρ) ≫ pointIdeal X 𝒩 hP hb ht =
    (constMap X 𝒩 b ≫ next ρ (const X 𝒩 P.carrier)) ≫ (Ideal.yoneda (laterConst X 𝒩 P)).arrow :=
  constMap_pointIdeal hP hb ht _ _ (Endpoint.ideal_bot hP hb ht)

/-- **`I^⊤` is principal at `⊤`.** -/
theorem pointIdeal_top : constMap X 𝒩 (Truth.top ρ) ≫ pointIdeal X 𝒩 hP hb ht =
    (constMap X 𝒩 t ≫ next ρ (const X 𝒩 P.carrier)) ≫ (Ideal.yoneda (laterConst X 𝒩 P)).arrow :=
  constMap_pointIdeal hP hb ht _ _ (Endpoint.ideal_top hP hb ht)

include hP hb ht in
/-- **A retraction of the internal unit on `▷ΔP` gives a map `Ω → P` fixing both endpoints.** -/
theorem exists_endpoint_map (σ : Subobject Ω) (x : 𝟙_ C ⟶ X)
    (r : (internalSubmonad X 𝒩 ρ σ).obj (laterConst X 𝒩 P) ⟶ laterConst X 𝒩 P)
    (hr : (internalSubmonad X 𝒩 ρ σ).unit (laterConst X 𝒩 P) ≫ r = 𝟙 _) :
    ∃ g : Ω ⟶ P.carrier, Truth.bot ρ ≫ g = b ∧ Truth.top ρ ≫ g = t := by
  let J := internalSubmonad X 𝒩 ρ σ
  let A := laterConst X 𝒩 P
  let I := pointIdeal X 𝒩 hP hb ht
  let f : const X 𝒩 Ω ⟶ shiftConst ρ X 𝒩 P.carrier :=
    J.restrict I (laterConst_admitted I) ≫ r.arrow
  -- on principal ideals `f` returns the generator
  have hf : ∀ (i : 𝟙_ C ⟶ Ω) (g : 𝟙_ C ⟶ P.carrier),
      constMap X 𝒩 i ≫ I = (constMap X 𝒩 g ≫ next ρ _) ≫ (Ideal.yoneda A).arrow →
        constMap X 𝒩 i ≫ f = constMap X 𝒩 g ≫ next ρ (const X 𝒩 P.carrier) := fun i g h => by
    have hu : (J.unit A).arrow ≫ (J.locus A).arrow = (Ideal.yoneda A).arrow :=
      congrArg OmegaFunctor.arrow (J.unit_incl A)
    have hr' : (J.unit A).arrow ≫ r.arrow = 𝟙 A.carrier := congrArg OmegaFunctor.arrow hr
    have e : constMap X 𝒩 i ≫ J.restrict I (laterConst_admitted I) =
        (constMap X 𝒩 g ≫ next ρ (const X 𝒩 P.carrier)) ≫ (J.unit A).arrow := by
      refine (cancel_mono (J.locus A).arrow).mp ?_
      rw [Category.assoc, J.restrict_arrow, Category.assoc, hu]
      exact h
    calc constMap X 𝒩 i ≫ f = (constMap X 𝒩 i ≫ J.restrict I (laterConst_admitted I)) ≫ r.arrow :=
          (Category.assoc _ _ _).symm
      _ = (constMap X 𝒩 g ≫ next ρ (const X 𝒩 P.carrier)) ≫ (J.unit A).arrow ≫ r.arrow := by
          rw [e, Category.assoc]
      _ = _ := by
          rw [hr']
          exact Category.comp_id _
  -- the value of `f` at stage one
  obtain ⟨g, hg⟩ := exists_hasVal (ρ := ρ) (k := 𝒩.zeroAt Ω)
    (a := constElement (oneAt 𝒩 Ω) (toUnit Ω ≫ x) (𝟙 Ω) ≫ f.arrow) (by
      rw [stage_comp, constElement_stage, oneAt])
  have key : ∀ (i : 𝟙_ C ⟶ Ω) (c : 𝟙_ C ⟶ P.carrier),
      constMap X 𝒩 i ≫ f = constMap X 𝒩 c ≫ next ρ (const X 𝒩 P.carrier) → i ≫ g = c :=
      fun i c h => by
    have h₁ := hg.comp i
    have e₁ : i ≫ constElement (oneAt 𝒩 Ω) (toUnit Ω ≫ x) (𝟙 Ω) ≫ f.arrow =
        succElement ρ (𝒩.zeroAt (𝟙_ C)) x c := by
      have m : ∀ {D : C} (j : 𝟙_ C ⟶ D),
          constElement (oneAt 𝒩 (𝟙_ C)) x (𝟙 (𝟙_ C)) ≫ (constMap X 𝒩 j).arrow =
            constElement (oneAt 𝒩 (𝟙_ C)) x j := fun j => by
        apply const_ext
        · rw [stage_comp, constElement_stage, constElement_stage]
        · rw [base_comp, constElement_base, constElement_base]
        · rw [Category.assoc, constMap_val, ← Category.assoc, constElement_val, constElement_val,
            Category.id_comp]
      have hx : i ≫ toUnit Ω ≫ x = x := by
        rw [← Category.assoc, toUnit_unique (i ≫ toUnit Ω) (𝟙 _), Category.id_comp]
      rw [← Category.assoc, comp_constElement, comp_oneAt, hx, Category.comp_id, ← m i,
        Category.assoc, ← comp_arrow, h, comp_arrow, ← Category.assoc, m c, oneAt,
        constElement_next]
    rw [e₁] at h₁
    exact h₁.unique (hasVal_succElement _ _ _)
  exact ⟨g, key _ _ (hf _ _ (pointIdeal_bot hP hb ht)), key _ _ (hf _ _ (pointIdeal_top hP hb ht))⟩

end PointIdeals

/-! ## The diagram `▷ΔΣ` -/

section Sigma

variable [MonoidalClosed (InverseDiagram 𝒩 X)]
variable {σ : Subobject Ω} (hbot : σ.Factors (Truth.bot ρ)) (htop : σ.Factors (Truth.top ρ))

variable (X 𝒩) in
/-- The ideals `I^p` of `▷ΔΣ`. -/
abbrev sigmaPointIdeal :
    const X 𝒩 Ω ⟶ (Ideal.obj (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))).carrier :=
  pointIdeal X 𝒩 (OmegaCat.induced_separated (Truth.separated ρ) σ.arrow)
    (Endpoint.sigmaBot_isBottom hbot) (Endpoint.sigmaTop_isTop htop)

/-- **`I^p` is internally admitted.** -/
theorem sigmaPointIdeal_admitted :
    ((internalSubmonad X 𝒩 ρ σ).locus (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))).Factors
      (sigmaPointIdeal X 𝒩 hbot htop) := laterConst_admitted _

/-- If `I^p` at stage one comes from `J^st`, then `p` lies in `Σ`: `χ_{I^p₁}(id_Σ) = p`. -/
theorem factors_of_kappa (x : T ⟶ X) (p : T ⟶ Ω)
    (h : ∃ J : T ⟶ (stagedIdeals σ (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))).carrier.total,
      J ≫ (kappaIdeal σ (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))).arrow =
        constElement (oneAt 𝒩 T) x p ≫ (sigmaPointIdeal X 𝒩 hbot htop).arrow) : σ.Factors p := by
  rw [pointIdeal_stageOne] at h
  exact Endpoint.factors_of_admitted hbot htop ((exists_kappa_iff x _).mp h)

/-- **Stagewise admission of the whole family `I^p` would classify the generic `p : Ω` in `Σ`.** -/
theorem eq_top_of_kappa (x : 𝟙_ C ⟶ X)
    (h : ∃ J : const X 𝒩 Ω ⟶
        (stagedIdeals σ (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))).carrier,
      J ≫ kappaIdeal σ (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ)) =
        sigmaPointIdeal X 𝒩 hbot htop) : σ = ⊤ := by
  obtain ⟨J, hJ⟩ := h
  have k : σ.Factors (𝟙 Ω) := factors_of_kappa hbot htop (toUnit Ω ≫ x) (𝟙 Ω)
    ⟨constElement (oneAt 𝒩 Ω) (toUnit Ω ≫ x) (𝟙 Ω) ≫ J.arrow, by
      rw [Category.assoc, ← comp_arrow, hJ]⟩
  refine eq_of_holds fun T y => iff_of_true ?_ (IndexedLogic.holds_top y)
  have := holds_precomp k y
  rwa [Category.comp_id] at this

include hbot htop in
/-- **A retraction of the internal unit on `▷ΔΣ` gives a map `Ω → Σ` fixing both endpoints.** -/
theorem exists_fixing_endpoints (x : 𝟙_ C ⟶ X)
    (r : (internalSubmonad X 𝒩 ρ σ).obj (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ)) ⟶
      laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ))
    (hr : (internalSubmonad X 𝒩 ρ σ).unit (laterConst X 𝒩 (SemidecidableUpper.sigma ρ σ)) ≫ r =
      𝟙 _) : ∃ g : Ω ⟶ (σ : C), Truth.bot ρ ≫ g ≫ σ.arrow = Truth.bot ρ ∧
        Truth.top ρ ≫ g ≫ σ.arrow = Truth.top ρ := by
  obtain ⟨g, h₀, h₁⟩ := exists_endpoint_map
    (OmegaCat.induced_separated (Truth.separated ρ) σ.arrow)
    (Endpoint.sigmaBot_isBottom hbot) (Endpoint.sigmaTop_isTop htop) σ x r hr
  refine ⟨g, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Endpoint.sigmaBot_arrow]
  · rw [← Category.assoc, h₁, Endpoint.sigmaTop_arrow]

end Sigma

end InverseDiagram

end EffectiveDomainTheory
