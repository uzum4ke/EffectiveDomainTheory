import EffectiveDomainTheory.PartialFunctions.Guarded.InternalIdeals

/-!
# The pairing with upper tests in the topos of trees (Definition 34.21)

* **Upper tests into `ΔΣ`** over `Γ` have the components `u r₀ᵢ` for a unique family `u` of
  semidecidable upper predicates of `P₀` over `Γ₀` (`InverseDiagram.testsEquiv`,
  `InverseDiagram.testRel_iff`).
* **The entries of the pairing** are the truth values `χ_{Iᵢ}(u r₀ᵢ)` (`InverseDiagram.at_pairing`).
* **The criterion** (`InverseDiagram.admitted_iff`): the pairing factors through `ΔΣ` for every test
  exactly when `I₀ ∈ J(P₀)` and `χ_{Iᵢ}(u r₀ᵢ) = χ_{I₀}(u)` for all `i` and all `u`.
* If `P₀` is a point the second condition is automatic (`InverseDiagram.admitted_of_point`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice EffectiveTopos.Partiality

/-! ## Semidecidable upper predicates as relations -/

namespace SemidecidableUpper

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω}
variable (σ : Subobject Ω) {P : OmegaCat ρ}

/-- The relation `{(p, γ) | u(γ)(p)}` of a family of semidecidable upper predicates. -/
abbrev rel (u : Γ ⟶ (obj σ P).carrier) : Subobject (P.carrier ⊗ Γ) :=
  Family.changeParam (observation σ P) u

theorem holds_rel (u : Γ ⟶ (obj σ P).carrier) (p : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) :
    (rel σ u).Factors (lift p e) ↔ Truth.Holds ρ (value σ (e ≫ u) p) :=
  (Family.holds_changeParam _ _ _ _).trans (observation_holds σ P p (e ≫ u))

theorem admissible_rel (u : Γ ⟶ (obj σ P).carrier) : Admissible ρ σ (rel σ u) :=
  admissible_pullback ρ σ _ ⟨_, rfl⟩

/-- The relation is upward closed in `P`. -/
abbrev IsUpperRel (F : Subobject (P.carrier ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (j : T ⟶ Γ) (p q : T ⟶ P.carrier), P.relates p q →
    F.Factors (lift p j) → F.Factors (lift q j)

theorem isUpperRel_rel (u : Γ ⟶ (obj σ P).carrier) : IsUpperRel (P := P) (rel σ u) := by
  intro T j p q h hp
  rw [holds_rel] at hp ⊢
  exact upper σ _ h hp

theorem rel_injective {u u' : Γ ⟶ (obj σ P).carrier} (h : rel σ u = rel σ u') : u = u' :=
  ext σ fun T e p => Truth.ext (ρ := ρ) fun S d => by
    rw [comp_value, comp_value, ← Category.assoc, ← Category.assoc, ← holds_rel, ← holds_rel, h]

/-- **A classified upper relation is a family of semidecidable upper predicates.** -/
theorem exists_rel (F : Subobject (P.carrier ⊗ Γ)) (hF : Admissible ρ σ F)
    (hu : IsUpperRel (P := P) F) : ∃ u : Γ ⟶ (obj σ P).carrier, rel σ u = F := by
  obtain ⟨g, hg⟩ := hF
  have hv : ∀ ⦃T : C⦄ (p : T ⟶ P.carrier) (e : T ⟶ Γ),
      Truth.Holds ρ (lift p e ≫ g ≫ σ.arrow) ↔ F.Factors (lift p e) := fun T p e => by
    rw [Truth.holds_comp, hg]
  refine ⟨encode σ P g fun T e p q h => (Truth.relates_iff ρ _ _).mpr fun S d hp => ?_, ?_⟩
  · rw [← Category.assoc, comp_lift, hv] at hp ⊢
    exact hu _ _ _ (P.reindex d h) hp
  · refine eq_of_holds fun T w => ?_
    have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hw, holds_rel, value_encode, hv]

/-- `{(p, γ) | p ∈ I(γ), u(γ)(p)}`. -/
def members (u : Γ ⟶ (obj σ P).carrier) (I : Γ ⟶ (Ideal.obj P).carrier) :
    Subobject (P.carrier ⊗ Γ) :=
  Family.changeParam (Ideal.family P) I ⊓ rel σ u

theorem factors_members (u : Γ ⟶ (obj σ P).carrier) (I : Γ ⟶ (Ideal.obj P).carrier)
    (p : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) : (members σ u I).Factors (lift p e) ↔
      Ideal.Mem P p (e ≫ I) ∧ (rel σ u).Factors (lift p e) :=
  (holds_inf _ _ _).trans (and_congr
    (Family.holds_changeParam (Ideal.family P) I p e) Iff.rfl)

/-- The truth value of the pairing, as an existential statement. -/
theorem homEquiv_pairing (u : Γ ⟶ (obj σ P).carrier) (I : Γ ⟶ (Ideal.obj P).carrier) :
    ρ.homEquiv (lift u I ≫ pairing σ P) = existsOn P.carrier (members σ u I) := by
  refine eq_of_holds fun T e => ?_
  rw [← Truth.holds_comp, comp_lift_pairing, holds_pairing, holds_existsOn]
  have key : ∀ ⦃S : C⦄ (d : S ⟶ T) (p : S ⟶ P.carrier),
      (members σ u I).Factors (lift p (d ≫ e)) ↔
        Ideal.Mem P p (d ≫ e ≫ I) ∧ Truth.Holds ρ (value σ (d ≫ e ≫ u) p) := fun S d p => by
    refine (factors_members σ u I p (d ≫ e)).trans (and_congr ?_ ?_)
    · exact iff_of_eq (congrArg (Ideal.Mem P p) (Category.assoc d e I))
    · exact (holds_rel σ u p (d ≫ e)).trans
        (iff_of_eq (congrArg (fun t => Truth.Holds ρ (value σ t p)) (Category.assoc d e u)))
  constructor
  · exact fun h => h.map fun S d ⟨p, hp⟩ => ⟨p, (key d p).mpr hp⟩
  · exact fun h => h.map fun S d ⟨p, hp⟩ => ⟨p, (key d p).mp hp⟩

/-- The pairing lies in `Σ` when its truth value is classified by `Σ`. -/
theorem factors_pairing_iff (u : Γ ⟶ (obj σ P).carrier) (I : Γ ⟶ (Ideal.obj P).carrier) :
    σ.Factors (lift u I ≫ pairing σ P) ↔
      Admissible ρ σ (existsOn P.carrier (members σ u I)) := by
  rw [← homEquiv_pairing, admissible_iff_factors, Equiv.symm_apply_apply]

end SemidecidableUpper

/-- An existential statement of a slice, on elements of the total objects. -/
theorem Slice.factors_lower_existsOn {C : Type u} [Category.{v} C] [Regular C]
    [CartesianMonoidalCategory C] {B T : C} {A G : Over B} (F : Subobject (A ⊗ G))
    (x : T ⟶ G.left) {Φ : ∀ ⦃S : C⦄, (S ⟶ A.left) → (S ⟶ G.left) → Prop}
    (hF : ∀ ⦃V : Over B⦄ (a : V ⟶ A) (y : V ⟶ G), F.Factors (lift a y) ↔ Φ a.left y.left)
    (hw : ∀ ⦃S : C⦄ (a : S ⟶ A.left) (y : S ⟶ G.left), Φ a y → a ≫ A.hom = y ≫ G.hom) :
    (lower (existsOn A F)).Factors x ↔
      Locally T (fun S e => ∃ a : S ⟶ A.left, Φ a (e ≫ x)) := by
  refine (factors_lower_iff _ x).trans ((holds_existsOn F (Slice.over x)).trans ?_)
  refine Iff.trans ?_ (Slice.locally_left (W := Over.mk (x ≫ G.hom))
    (Φ := fun S e => ∃ a : S ⟶ A.left, Φ a (e ≫ x)))
  constructor
  · exact fun h => h.map fun V e ⟨a, ha⟩ => ⟨a.left, (hF a _).mp ha⟩
  · refine fun h => h.map fun V e ⟨a, ha⟩ => ?_
    have h₁ : a ≫ A.hom = V.hom := (hw _ _ ha).trans ((Category.assoc _ _ _).trans (Over.w e))
    exact ⟨Over.homMk a h₁, (hF _ _).mpr ha⟩

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Restriction to the stage zero -/

section Zero

variable (A : InverseDiagram 𝒩 X)

/-- The restriction to the stage zero. -/
def zeroPoint : A.total ⟶ A.total := (exists_zero (𝟙 A.total)).choose

variable {A}

theorem res_zeroPoint (a : T ⟶ A.total) : A.Res a (𝒩.zeroAt T) (a ≫ A.zeroPoint) := by
  have k := (exists_zero (𝟙 A.total)).choose_spec.comp a
  rwa [Category.comp_id, 𝒩.comp_zeroAt] at k

theorem zeroPoint_of_stage {a : T ⟶ A.total} (h : a ≫ A.stage = 𝒩.zeroAt T) :
    a ≫ A.zeroPoint = a := (res_zeroPoint a).eq_self h.symm

theorem zeroPoint_of_res {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N} (h : A.Res a m b) :
    b ≫ A.zeroPoint = a ≫ A.zeroPoint :=
  (h.trans (res_zeroPoint b)).unique (res_zeroPoint a)

variable (A) in
/-- `A₀`, over the base points at the stage zero. -/
def zeroFamily : Over (𝒩.N ⊗ X) := Over.mk ((zeroStage A).arrow ≫ lift A.stage A.base)

variable (A) in
/-- `A₀ ⊆ A`. -/
def zeroInclusion : zeroFamily A ⟶ family A := Over.homMk (zeroStage A).arrow

/-- An element at the stage zero, as an element of `A₀`. -/
theorem exists_zeroFamily {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family A)
    (h : W.hom ≫ fst _ _ = 𝒩.zeroAt W.left) :
    ∃ a₀ : W ⟶ zeroFamily A, a₀ ≫ zeroInclusion A = a := by
  have k : (zeroStage A).Factors a.left := (factors_zeroStage _).mpr ((family_stage a).trans h)
  have e : (zeroStage A).factorThru a.left k ≫ (zeroStage A).arrow = a.left :=
    Subobject.factorThru_arrow _ _ _
  refine ⟨Over.homMk ((zeroStage A).factorThru a.left k) ?_, Over.OverMorphism.ext e⟩
  change (zeroStage A).factorThru a.left k ≫ (zeroStage A).arrow ≫ lift A.stage A.base = W.hom
  rw [← Category.assoc, e]
  exact Over.w a

theorem zeroFamily_stage {W : Over (𝒩.N ⊗ X)} (a : W ⟶ zeroFamily A) :
    W.hom ≫ fst _ _ = 𝒩.zeroAt W.left := by
  have h := family_stage (a ≫ zeroInclusion A)
  have k : (zeroStage A).Factors (a ≫ zeroInclusion A).left := Subobject.factors_comp_arrow a.left
  exact h.symm.trans ((factors_zeroStage _).mp k)

instance : Mono (zeroInclusion A) where
  right_cancellation f g h := Over.OverMorphism.ext ((cancel_mono (zeroStage A).arrow).mp
    (congrArg CommaMorphism.left h))

end Zero

/-! ## Tests -/

section Tests

variable [MonoidalClosed (InverseDiagram 𝒩 X)] [∀ S : C, MonoidalClosed (Over S)]
variable (σ : Subobject Ω) {P : OmegaCat (truthRepresentation X 𝒩 ρ)}
variable {Γ Δ : InverseDiagram 𝒩 X}

/-- The upper tests of `P` into `ΔΣ`. -/
abbrev Tests (P : OmegaCat (truthRepresentation X 𝒩 ρ)) : InverseDiagram 𝒩 X :=
  (SemidecidableUpper.obj (constSigma X 𝒩 σ) P).carrier

/-- The semidecidable upper predicates of the posets `Pₙ`. -/
abbrev StageTests (P : OmegaCat (truthRepresentation X 𝒩 ρ)) : Over (𝒩.N ⊗ X) :=
  (SemidecidableUpper.obj (sigma σ (𝒩.N ⊗ X)) (fibres P)).carrier

/-- `a ∈ u(γ)` for a test `u` over `Γ`. -/
abbrev testRel (u : Γ ⟶ Tests σ P) : Subobject (P.carrier ⊗ Γ) :=
  SemidecidableUpper.rel (constSigma X 𝒩 σ) u

/-- `a ∈ u(w)` for a family of semidecidable upper predicates of the stages. -/
def TestAt {W : Over (𝒩.N ⊗ X)} (u : W ⟶ StageTests σ P) (a : T ⟶ P.carrier.total)
    (w : T ⟶ W.left) : Prop :=
  ∃ h : a ≫ lift P.carrier.stage P.carrier.base = w ≫ W.hom,
    (SemidecidableUpper.rel (sigma σ (𝒩.N ⊗ X)) u).Factors
      (lift (asFamily (A := P.carrier) a _ h) (Slice.over w))

variable {σ}

theorem testAt_iff {W V : Over (𝒩.N ⊗ X)} (u : W ⟶ StageTests σ P) (a : V ⟶ family P.carrier)
    (w : V ⟶ W) : TestAt σ u a.left w.left ↔
      (SemidecidableUpper.rel (sigma σ (𝒩.N ⊗ X)) u).Factors (lift a w) := by
  have hV : w.left ≫ W.hom = V.hom := Over.w w
  let i : V ⟶ Over.mk (w.left ≫ W.hom) := Over.homMk (𝟙 _) ((Category.id_comp _).trans hV)
  let j : Over.mk (w.left ≫ W.hom) ⟶ V := Over.homMk (𝟙 _) ((Category.id_comp _).trans hV.symm)
  constructor
  · rintro ⟨h, k⟩
    have k' := holds_precomp k i
    rw [comp_lift] at k'
    have e₁ : i ≫ asFamily (A := P.carrier) a.left _ h = a :=
      Over.OverMorphism.ext (Category.id_comp _)
    have e₂ : i ≫ Slice.over w.left = w := Over.OverMorphism.ext (Category.id_comp _)
    rwa [e₁, e₂] at k'
  · intro k
    refine ⟨(Over.w a).trans hV.symm, ?_⟩
    have k' := holds_precomp k j
    rw [comp_lift] at k'
    have e₁ : j ≫ a = asFamily (A := P.carrier) a.left _ ((Over.w a).trans hV.symm) :=
      Over.OverMorphism.ext (Category.id_comp _)
    have e₂ : j ≫ w = Slice.over w.left := Over.OverMorphism.ext (Category.id_comp _)
    rwa [e₁, e₂] at k'

theorem testAt_comp {W V : Over (𝒩.N ⊗ X)} (g : V ⟶ W) (u : W ⟶ StageTests σ P)
    (a : T ⟶ P.carrier.total) (v : T ⟶ V.left) :
    TestAt σ (g ≫ u) a v ↔ TestAt σ u a (v ≫ g.left) := by
  have key : ∀ h : a ≫ lift P.carrier.stage P.carrier.base = v ≫ V.hom,
      TestAt σ (g ≫ u) a v ↔ TestAt σ u a (v ≫ g.left) := fun h => by
    let a' := asFamily (A := P.carrier) a _ h
    let v' : Over.mk (v ≫ V.hom) ⟶ V := Slice.over v
    refine (testAt_iff (g ≫ u) a' v').trans (Iff.trans ?_ (testAt_iff u a' (v' ≫ g)).symm)
    rw [SemidecidableUpper.holds_rel, SemidecidableUpper.holds_rel, Category.assoc]
  constructor
  · exact fun h => (key h.1).mp h
  · intro h
    refine (key (h.1.trans ?_)).mpr h
    rw [Category.assoc, Over.w g]

theorem TestAt.comp {W : Over (𝒩.N ⊗ X)} {u : W ⟶ StageTests σ P} {a : T ⟶ P.carrier.total}
    {w : T ⟶ W.left} (h : TestAt σ u a w) (e : S ⟶ T) : TestAt σ u (e ≫ a) (e ≫ w) := by
  obtain ⟨h₁, h₂⟩ := h
  let e' : Over.mk ((e ≫ w) ≫ W.hom) ⟶ Over.mk (w ≫ W.hom) :=
    Over.homMk e (Category.assoc _ _ _).symm
  refine ⟨by rw [Category.assoc, h₁, Category.assoc], ?_⟩
  have k := holds_precomp h₂ e'
  rw [comp_lift] at k
  exact k

/-- Upward closure at elements. -/
theorem TestAt.upper {W : Over (𝒩.N ⊗ X)} {u : W ⟶ StageTests σ P} {a b : T ⟶ P.carrier.total}
    {w : T ⟶ W.left} (h : TestAt σ u a w) (hab : Below P a b) : TestAt σ u b w := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨(family_eq hab.stage hab.base).trans h₁, ?_⟩
  refine SemidecidableUpper.isUpperRel_rel _ u _ _ _ ?_ h₂
  exact (fibres_relates P _ _).mpr hab

/-- **A test is determined by its part at the stage zero**: it is `u r₀ᵢ` at the stage `i`. -/
theorem testRel_zero (u : Γ ⟶ Tests σ P) (a : T ⟶ P.carrier.total) (γ : T ⟶ Γ.total)
    (hs : a ≫ P.carrier.stage = γ ≫ Γ.stage) (hb : a ≫ P.carrier.base = γ ≫ Γ.base) :
    Related (testRel σ u) a γ ↔
      Related (testRel σ u) (a ≫ P.carrier.zeroPoint) (γ ≫ Γ.zeroPoint) := by
  have h := ((admissible_iff _).mp (SemidecidableUpper.admissible_rel (constSigma X 𝒩 σ) u)).2
  have ha := res_zeroPoint a
  have hγ := res_zeroPoint γ
  have hs' : (a ≫ P.carrier.zeroPoint) ≫ P.carrier.stage = (γ ≫ Γ.zeroPoint) ≫ Γ.stage := by
    rw [ha.stage, hγ.stage]
  have hb' : (a ≫ P.carrier.zeroPoint) ≫ P.carrier.base = (γ ≫ Γ.zeroPoint) ≫ Γ.base := by
    rw [ha.base, hγ.base, hb]
  rw [related_iff_pair hs hb, related_iff_pair hs' hb']
  exact h (res_pair ha hγ hs hb hs' hb')

/-- The part at the stage zero of a test. -/
theorem exists_zeroTest (u : Γ ⟶ Tests σ P) : ∃ u₀ : zeroFamily Γ ⟶ StageTests σ P,
    ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family P.carrier) (γ : W ⟶ zeroFamily Γ),
      TestAt σ u₀ a.left γ.left ↔ Related (testRel σ u) a.left (γ ≫ zeroInclusion Γ).left := by
  let F : Subobject (family P.carrier ⊗ zeroFamily Γ) :=
    (Subobject.pullback (family P.carrier ◁ zeroInclusion Γ)).obj (stageFam (testRel σ u))
  have hF : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family P.carrier) (γ : W ⟶ zeroFamily Γ),
      F.Factors (lift a γ) ↔ Related (testRel σ u) a.left (γ ≫ zeroInclusion Γ).left :=
    fun W a γ => by
      refine (holds_pull _ _ _).trans ?_
      rw [lift_whiskerLeft, factors_stageFam]
  have hadm : Admissible (rho ρ (𝒩.N ⊗ X)) (sigma σ (𝒩.N ⊗ X)) F := by
    rw [Slice.admissible_iff]
    have h := ((admissible_iff _).mp (SemidecidableUpper.admissible_rel (constSigma X 𝒩 σ) u)).1
    -- the comparison of the fibre product with the zero stage of the product
    let U := family P.carrier ⊗ zeroFamily Γ
    let p := (fst (family P.carrier) (zeroFamily Γ))
    let q := (snd (family P.carrier) (zeroFamily Γ)) ≫ zeroInclusion Γ
    have hU : U.hom ≫ fst _ _ = 𝒩.zeroAt U.left := zeroFamily_stage (snd _ (zeroFamily Γ))
    let c : U.left ⟶ (P.carrier ⊗ Γ).total := pair p.left q.left
      (by rw [family_stage, family_stage]) (by rw [family_base, family_base])
    have hc : (zeroStage (P.carrier ⊗ Γ)).Factors c := (factors_zeroStage _).mpr (by
      rw [pair_stage, family_stage, hU])
    have k := admissible_pullback ρ σ ((zeroStage (P.carrier ⊗ Γ)).factorThru c hc) h
    have e : lower F = (Subobject.pullback ((zeroStage (P.carrier ⊗ Γ)).factorThru c hc)).obj
        (zeroPart (testRel σ u)) := eq_of_holds fun T w => by
      refine Iff.trans ?_ (holds_pull _ _ _).symm
      rw [factors_zeroPart, Category.assoc, Subobject.factorThru_arrow]
      let w' : Over.mk (w ≫ U.hom) ⟶ U := Slice.over w
      have hw : w' = lift (w' ≫ p) (w' ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      refine (factors_lower F w').trans ?_
      rw [hw, hF, ← related_iff_at]
      refine iff_of_eq (congrArg₂ (Related (testRel σ u)) ?_ ?_)
      · rw [Category.assoc, pair_fst]
        rfl
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (pair_snd _ _ _ _))).symm
        exact Category.assoc _ _ _
    rw [e]
    exact k
  obtain ⟨u₀, hu₀⟩ := SemidecidableUpper.exists_rel (P := fibres P) (sigma σ (𝒩.N ⊗ X)) F hadm
    fun W j a b hab ha => by
      rw [hF] at ha ⊢
      have k := SemidecidableUpper.isUpperRel_rel (constSigma X 𝒩 σ) u
        (extension (j ≫ zeroInclusion Γ)) (extension a) (extension b)
        ((related_extension P.matrix a b).mpr ((fibres_relates P a b).mp hab))
        ((related_extension _ _ _).mpr ha)
      exact (related_extension _ _ _).mp k
  exact ⟨u₀, fun W a γ => (testAt_iff u₀ a γ).trans (by rw [hu₀, hF])⟩

/-- **Existence of tests**: `u r₀ᵢ` is a test for every family `u` of semidecidable upper
predicates of `P₀`. -/
theorem exists_test (u₀ : zeroFamily Γ ⟶ StageTests σ P) : ∃ u : Γ ⟶ Tests σ P,
    ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family P.carrier) (γ : W ⟶ zeroFamily Γ),
      Related (testRel σ u) a.left (γ ≫ zeroInclusion Γ).left ↔ TestAt σ u₀ a.left γ.left := by
  let A := P.carrier ⊗ Γ
  let W₀ : Over (𝒩.N ⊗ X) := Over.mk (A.zeroPoint ≫ lift A.stage A.base)
  have hW₀ : W₀.hom ≫ fst _ _ = 𝒩.zeroAt W₀.left := by
    have k := (res_zeroPoint (𝟙 A.total)).stage
    rw [Category.id_comp] at k
    refine Eq.trans ?_ k
    change (A.zeroPoint ≫ lift A.stage A.base) ≫ fst _ _ = _
    rw [Category.assoc, lift_fst]
  let p : W₀ ⟶ family P.carrier := Over.homMk (A.zeroPoint ≫ (fst P.carrier Γ).arrow) (by
    change (_ ≫ _) ≫ lift P.carrier.stage P.carrier.base = _
    rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
    rfl)
  let q : W₀ ⟶ family Γ := Over.homMk (A.zeroPoint ≫ (snd P.carrier Γ).arrow) (by
    change (_ ≫ _) ≫ lift Γ.stage Γ.base = _
    rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
    rfl)
  obtain ⟨q₀, hq₀⟩ := exists_zeroFamily q hW₀
  let F := SemidecidableUpper.rel (sigma σ (𝒩.N ⊗ X)) u₀
  let L : Subobject A.total := pull (lift p q₀).left (lower F)
  have hL : ∀ ⦃T : C⦄ (w : T ⟶ A.total), L.Factors w ↔
      TestAt σ u₀ (w ≫ p.left) (w ≫ q₀.left) := fun T w => by
    rw [holds_pull]
    let w' : Over.mk (w ≫ W₀.hom) ⟶ W₀ := Slice.over (X := W₀) w
    refine (factors_lower F (w' ≫ lift p q₀)).trans ?_
    rw [comp_lift]
    exact (testAt_iff u₀ (w' ≫ p) (w' ≫ q₀)).symm
  have hq : ∀ ⦃T : C⦄ {w w' : T ⟶ A.total}, w ≫ A.zeroPoint = w' ≫ A.zeroPoint →
      w ≫ q₀.left = w' ≫ q₀.left := fun T w w' h => by
    apply (cancel_mono (zeroStage Γ).arrow).mp
    have e : q₀.left ≫ (zeroStage Γ).arrow = A.zeroPoint ≫ (snd P.carrier Γ).arrow :=
      congrArg CommaMorphism.left hq₀
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, h, Category.assoc]
  have hp : ∀ ⦃T : C⦄ {w w' : T ⟶ A.total}, w ≫ A.zeroPoint = w' ≫ A.zeroPoint →
      w ≫ p.left = w' ≫ p.left := fun T w w' h => by
    change w ≫ A.zeroPoint ≫ _ = w' ≫ A.zeroPoint ≫ _
    rw [← Category.assoc, h, Category.assoc]
  have hcl : IsClosed A L := fun T w w' m hr hw => by
    rw [hL] at hw ⊢
    rwa [hp (zeroPoint_of_res hr), hq (zeroPoint_of_res hr)]
  let G : Subobject A := ofStages L hcl
  have hG : ∀ ⦃T : C⦄ (w : T ⟶ A.total), At G w ↔ TestAt σ u₀ (w ≫ p.left) (w ≫ q₀.left) :=
    fun T w => (at_ofStages L hcl w).trans (hL w)
  -- the relation at the stage zero
  have hzero : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family P.carrier) (γ : W ⟶ zeroFamily Γ),
      Related G a.left (γ ≫ zeroInclusion Γ).left ↔ TestAt σ u₀ a.left γ.left := fun W a γ => by
    have hs : a.left ≫ P.carrier.stage = (γ ≫ zeroInclusion Γ).left ≫ Γ.stage := by
      rw [family_stage, family_stage]
    have hb : a.left ≫ P.carrier.base = (γ ≫ zeroInclusion Γ).left ≫ Γ.base := by
      rw [family_base, family_base]
    let w := pair a.left (γ ≫ zeroInclusion Γ).left hs hb
    have hw : w ≫ A.zeroPoint = w := zeroPoint_of_stage (by
      rw [pair_stage, family_stage, zeroFamily_stage γ])
    rw [related_iff_pair hs hb, hG]
    have e₁ : w ≫ p.left = a.left := by
      change w ≫ A.zeroPoint ≫ (fst P.carrier Γ).arrow = _
      rw [← Category.assoc, hw, pair_fst]
    have e₂ : w ≫ q₀.left = γ.left := by
      apply (cancel_mono (zeroStage Γ).arrow).mp
      have e : q₀.left ≫ (zeroStage Γ).arrow = A.zeroPoint ≫ (snd P.carrier Γ).arrow :=
        congrArg CommaMorphism.left hq₀
      rw [Category.assoc, e, ← Category.assoc, hw, pair_snd]
      rfl
    change TestAt σ u₀ (w ≫ p.left) (w ≫ q₀.left) ↔ _
    rw [e₁, e₂]
  have hadm : Admissible (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ) G := by
    refine (admissible_iff G).mpr ⟨?_, fun T w w₀ hr => ?_⟩
    · have hF := (Slice.admissible_iff F).mp
        (SemidecidableUpper.admissible_rel (sigma σ (𝒩.N ⊗ X)) u₀)
      have k := admissible_pullback ρ σ ((zeroStage A).arrow ≫ (lift p q₀).left) hF
      have e : zeroPart G = (Subobject.pullback ((zeroStage A).arrow ≫ (lift p q₀).left)).obj
          (lower F) := eq_of_holds fun T w => by
        rw [factors_zeroPart, hG, ← hL]
        refine (holds_pull _ _ _).trans (Iff.trans ?_ (holds_pull _ _ _).symm)
        rw [Category.assoc]
      rw [e]
      exact k
    · rw [hG, hG, hp (zeroPoint_of_res hr), hq (zeroPoint_of_res hr)]
  obtain ⟨u, hu⟩ := SemidecidableUpper.exists_rel (P := P) (constSigma X 𝒩 σ) G hadm
    fun D j a b hab ha => by
      have ha' := (factors_lift_iff a j).mp ha
      have hab' := (below_iff a b).mp hab
      refine (factors_lift_iff b j).mpr ?_
      have hs := ha'.stage
      have hb := ha'.base
      have hs' := hab'.stage.symm.trans hs
      have hb' := hab'.base.symm.trans hb
      rw [related_iff_pair hs hb, hG] at ha'
      rw [related_iff_pair hs' hb', hG]
      have hz : ∀ (x : D.total ⟶ P.carrier.total) (h₁ h₂),
          pair x j.arrow h₁ h₂ ≫ p.left = x ≫ P.carrier.zeroPoint := fun x h₁ h₂ => by
        have k := (fst P.carrier Γ).natural (res_zeroPoint (pair x j.arrow h₁ h₂))
        rw [pair_fst, Category.assoc] at k
        exact k.unique (res_zeroPoint x)
      have hz' : ∀ (x y : D.total ⟶ P.carrier.total) (h₁ h₂ h₃ h₄),
          pair x j.arrow h₁ h₂ ≫ q₀.left = pair y j.arrow h₃ h₄ ≫ q₀.left :=
        fun x y h₁ h₂ h₃ h₄ => by
          apply (cancel_mono (zeroStage Γ).arrow).mp
          have e : q₀.left ≫ (zeroStage Γ).arrow = A.zeroPoint ≫ (snd P.carrier Γ).arrow :=
            congrArg CommaMorphism.left hq₀
          rw [Category.assoc, Category.assoc, e]
          have k := (snd P.carrier Γ).natural (res_zeroPoint (pair x j.arrow h₁ h₂))
          have k' := (snd P.carrier Γ).natural (res_zeroPoint (pair y j.arrow h₃ h₄))
          rw [pair_snd, Category.assoc] at k k'
          exact k.unique k'
      rw [hz] at ha' ⊢
      rw [hz' b.arrow a.arrow hs' hb' hs hb]
      exact ha'.upper (hab'.res (res_zeroPoint _) (res_zeroPoint _))
  exact ⟨u, fun W a γ => by
    rw [← hzero a γ]
    exact iff_of_eq (congrArg (fun t => Related t _ _) hu)⟩

theorem stageTest_ext {W : Over (𝒩.N ⊗ X)} {u u' : W ⟶ StageTests σ P}
    (h : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (a : V ⟶ family P.carrier) (w : V ⟶ W),
      TestAt σ u a.left w.left ↔ TestAt σ u' a.left w.left) : u = u' :=
  SemidecidableUpper.rel_injective (P := fibres P) (sigma σ (𝒩.N ⊗ X)) (eq_of_holds fun V x => by
    have hx : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hx, ← testAt_iff, ← testAt_iff]
    exact h _ _)

theorem test_ext {u u' : Γ ⟶ Tests σ P}
    (h : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family P.carrier) (γ : W ⟶ zeroFamily Γ),
      Related (testRel σ u) a.left (γ ≫ zeroInclusion Γ).left ↔
        Related (testRel σ u') a.left (γ ≫ zeroInclusion Γ).left) : u = u' := by
  refine SemidecidableUpper.rel_injective (P := P) (constSigma X 𝒩 σ) (related_ext
    fun W a γ => ?_)
  have hs : a.left ≫ P.carrier.stage = γ.left ≫ Γ.stage := by rw [family_stage, family_stage]
  have hb : a.left ≫ P.carrier.base = γ.left ≫ Γ.base := by rw [family_base, family_base]
  rw [testRel_zero u _ _ hs hb, testRel_zero u' _ _ hs hb]
  have ha := res_zeroPoint a.left
  have hγ := res_zeroPoint γ.left
  let V : Over (𝒩.N ⊗ X) := Over.mk ((γ.left ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base)
  let γ' : V ⟶ family Γ := asFamily (A := Γ) (γ.left ≫ Γ.zeroPoint) _ rfl
  obtain ⟨a', ha'⟩ := exists_family (A := P.carrier) (W := V) (a.left ≫ P.carrier.zeroPoint) γ'
    (ha.stage.trans hγ.stage.symm) (ha.base.trans (hb.trans hγ.base.symm))
  obtain ⟨γ₀, hγ₀⟩ := exists_zeroFamily γ' (by
    change ((γ.left ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ≫ fst _ _ = _
    rw [Category.assoc, lift_fst, hγ.stage]
    rfl)
  have k := h a' γ₀
  rw [ha', hγ₀] at k
  exact k

variable (σ P Γ) in
/-- **Upper tests into `ΔΣ` have the components `u r₀ᵢ` for a unique `u` at the stage zero.** -/
def testsEquiv : (Γ ⟶ Tests σ P) ≃ (zeroFamily Γ ⟶ StageTests σ P) where
  toFun u := (exists_zeroTest u).choose
  invFun u₀ := (exists_test u₀).choose
  left_inv u := test_ext fun W a γ =>
    ((exists_test _).choose_spec a γ).trans ((exists_zeroTest u).choose_spec a γ)
  right_inv u₀ := stageTest_ext fun W a γ =>
    ((exists_zeroTest _).choose_spec a γ).trans ((exists_test u₀).choose_spec a γ)

/-- The members of a test at any stage: `a ∈ u(γ)` when `a|₀ ∈ u₀(γ|₀)`. -/
theorem testRel_iff (u : Γ ⟶ Tests σ P) {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family P.carrier)
    (γ : W ⟶ family Γ) {W₀ : Over (𝒩.N ⊗ X)} (c : W₀.left ⟶ W.left)
    (a₀ : W₀ ⟶ family P.carrier) (γ₀ : W₀ ⟶ zeroFamily Γ)
    (ha : a₀.left = c ≫ a.left ≫ P.carrier.zeroPoint)
    (hγ : (γ₀ ≫ zeroInclusion Γ).left = c ≫ γ.left ≫ Γ.zeroPoint) :
    Related (testRel σ u) (c ≫ a.left) (c ≫ γ.left) ↔
      TestAt σ (testsEquiv σ P Γ u) a₀.left γ₀.left := by
  have hs : (c ≫ a.left) ≫ P.carrier.stage = (c ≫ γ.left) ≫ Γ.stage := by
    rw [Category.assoc, family_stage, Category.assoc, family_stage]
  have hb : (c ≫ a.left) ≫ P.carrier.base = (c ≫ γ.left) ≫ Γ.base := by
    rw [Category.assoc, family_base, Category.assoc, family_base]
  rw [testRel_zero u _ _ hs hb, Category.assoc, Category.assoc, ← ha, ← hγ]
  exact ((exists_zeroTest u).choose_spec a₀ γ₀).symm

end Tests

/-! ## The pairing and the criterion -/

section Pairing

variable [MonoidalClosed (InverseDiagram 𝒩 X)] [∀ S : C, MonoidalClosed (Over S)]
variable (σ : Subobject Ω) {P : OmegaCat (truthRepresentation X 𝒩 ρ)}
variable {Γ Δ : InverseDiagram 𝒩 X}

/-- **The entries of the pairing** are the truth values `∃ a ∈ Iᵢ, a ∈ u r₀ᵢ`. -/
theorem at_pairing (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) (γ : T ⟶ Γ.total) :
    At ((truthRepresentation X 𝒩 ρ).homEquiv (lift u I ≫
      SemidecidableUpper.pairing (constSigma X 𝒩 σ) P)) γ ↔
        Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, MemAt I a (e ≫ γ) ∧
          Related (testRel σ u) a (e ≫ γ)) := by
  rw [SemidecidableUpper.homEquiv_pairing, at_existsOn]
  simp only [SemidecidableUpper.members, related_inf]

/-- **`J^int`**: admission in the topos of trees, using `ΔΣ` (Definition 34.21). -/
abbrev internalSubmonad (X : C) (𝒩 : NumeralObject C) (ρ : SubobjectRepresentableBy Ω)
    [MonoidalClosed (InverseDiagram 𝒩 X)] (σ : Subobject Ω) :
    IdealSubmonad (truthRepresentation X 𝒩 ρ) :=
  Admitted.submonad (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ)

/-- `χ_{I₀}(u)`: the truth value of the pairing at the stage zero below `γ`. -/
def InitialPairing (I : Γ ⟶ (Ideal.obj P).carrier) (γ : T ⟶ Γ.total)
    (u : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ StageTests σ P) : Prop :=
  Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, MemAt I a (e ≫ γ ≫ Γ.zeroPoint) ∧
    TestAt σ u a e)

/-- `χ_{Iᵢ}(u r₀ᵢ)`: the truth value of the pairing at the stage of `γ`. -/
def StagePairing (I : Γ ⟶ (Ideal.obj P).carrier) (γ : T ⟶ Γ.total)
    (u : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ StageTests σ P) : Prop :=
  Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, MemAt I a (e ≫ γ) ∧
    TestAt σ u (a ≫ P.carrier.zeroPoint) e)

variable {σ}

/-- One inclusion holds for every ideal: its members restrict to members. -/
theorem StagePairing.initial {I : Γ ⟶ (Ideal.obj P).carrier} {γ : T ⟶ Γ.total}
    {u : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ StageTests σ P}
    (h : StagePairing σ I γ u) : InitialPairing σ I γ u :=
  h.map fun S e ⟨a, ha, hu⟩ => ⟨a ≫ P.carrier.zeroPoint, by
    rw [← Category.assoc]
    exact ha.res (res_zeroPoint a) (res_zeroPoint _), hu⟩

/-- The truth value of the pairing. -/
def pairingTruth (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) : Subobject Γ :=
  (truthRepresentation X 𝒩 ρ).homEquiv (lift u I ≫
    SemidecidableUpper.pairing (constSigma X 𝒩 σ) P)

/-- The pairing with the test extending `u` from the stage zero. -/
theorem at_pairingTruth_iff (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) (γ : T ⟶ Γ.total)
    (g : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ zeroFamily Γ)
    (hg : (g ≫ zeroInclusion Γ).left = γ ≫ Γ.zeroPoint) :
    (At (pairingTruth u I) γ ↔
        StagePairing σ I γ (g ≫ testsEquiv σ P Γ u)) ∧
    (At (pairingTruth u I) (γ ≫ Γ.zeroPoint) ↔
        InitialPairing σ I γ (g ≫ testsEquiv σ P Γ u)) := by
  have key : ∀ ⦃S : C⦄ (e : S ⟶ T) (δ : S ⟶ Γ.total) (a : S ⟶ P.carrier.total)
      (hδ : δ ≫ Γ.zeroPoint = e ≫ γ ≫ Γ.zeroPoint) (hs : a ≫ P.carrier.stage = δ ≫ Γ.stage)
      (hb : a ≫ P.carrier.base = δ ≫ Γ.base), Related (testRel σ u) a δ ↔
        TestAt σ (g ≫ testsEquiv σ P Γ u) (a ≫ P.carrier.zeroPoint) e := by
    intro S e δ a hδ hs hb
    let W : Over (𝒩.N ⊗ X) := Over.mk (δ ≫ lift Γ.stage Γ.base)
    let W₀ : Over (𝒩.N ⊗ X) := Over.mk (e ≫ (γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base)
    let e' : W₀ ⟶ Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) := Over.homMk e
    let δ' : W ⟶ family Γ := asFamily (A := Γ) δ _ rfl
    obtain ⟨a', ha'⟩ := exists_family (A := P.carrier) (W := W) a δ' hs hb
    have hgl : (e' ≫ g ≫ zeroInclusion Γ).left = e ≫ γ ≫ Γ.zeroPoint := by
      rw [Over.comp_left, hg]
      rfl
    have ha₀ := res_zeroPoint a
    have hδ₀ := res_zeroPoint δ
    obtain ⟨a₀, ha₀'⟩ := exists_family (A := P.carrier) (W := W₀) (a ≫ P.carrier.zeroPoint)
      (e' ≫ g ≫ zeroInclusion Γ) (by rw [hgl, ← hδ, ha₀.stage, hδ₀.stage])
        (by rw [hgl, ← hδ, ha₀.base, hδ₀.base, hb])
    have k := testRel_iff u a' δ' (W₀ := W₀) (𝟙 S) a₀ (e' ≫ g) (by
      rw [ha₀', ha']
      exact (Category.id_comp _).symm) (by
      rw [Category.assoc, hgl, ← hδ]
      exact (Category.id_comp _).symm)
    refine (iff_of_eq (congrArg₂ (Related (testRel σ u)) ((Category.id_comp _).trans ha')
      (Category.id_comp _))).symm.trans (k.trans ?_)
    rw [ha₀', testAt_comp]
    exact Iff.rfl
  constructor
  · rw [pairingTruth, at_pairing]
    refine ⟨fun h => h.map ?_, fun h => h.map ?_⟩
    · rintro S e ⟨a, ha, hu⟩
      exact ⟨a, ha, (key e _ a (Category.assoc _ _ _) ha.stage ha.base).mp hu⟩
    · rintro S e ⟨a, ha, hu⟩
      exact ⟨a, ha, (key e _ a (Category.assoc _ _ _) ha.stage ha.base).mpr hu⟩
  · rw [pairingTruth, at_pairing]
    have hz : ∀ ⦃S : C⦄ (e : S ⟶ T), (e ≫ γ ≫ Γ.zeroPoint) ≫ Γ.stage = 𝒩.zeroAt S := fun S e => by
      rw [Category.assoc, (res_zeroPoint γ).stage, 𝒩.comp_zeroAt]
    have hz' : ∀ ⦃S : C⦄ (e : S ⟶ T), (e ≫ γ ≫ Γ.zeroPoint) ≫ Γ.zeroPoint =
        e ≫ γ ≫ Γ.zeroPoint := fun S e => zeroPoint_of_stage (hz e)
    refine ⟨fun h => h.map ?_, fun h => h.map ?_⟩
    · rintro S e ⟨a, ha, hu⟩
      have e₁ : a ≫ P.carrier.zeroPoint = a := zeroPoint_of_stage (ha.stage.trans (hz e))
      have k := (key e _ a (hz' e) ha.stage ha.base).mp hu
      rw [e₁] at k
      exact ⟨a, ha, k⟩
    · rintro S e ⟨a, ha, hu⟩
      have e₁ : a ≫ P.carrier.zeroPoint = a := zeroPoint_of_stage (ha.stage.trans (hz e))
      refine ⟨a, ha, (key e _ a (hz' e) ha.stage ha.base).mpr ?_⟩
      rw [e₁]
      exact hu

/-- The base point below `γ` as an element of `Γ₀`. -/
theorem exists_basePoint (γ : T ⟶ Γ.total) :
    ∃ g : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ zeroFamily Γ,
      (g ≫ zeroInclusion Γ).left = γ ≫ Γ.zeroPoint := by
  obtain ⟨g, hg⟩ := exists_zeroFamily (asFamily (A := Γ) (γ ≫ Γ.zeroPoint) _ rfl) (by
    change ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ≫ fst _ _ = _
    rw [Category.assoc, lift_fst, (res_zeroPoint γ).stage]
    rfl)
  exact ⟨g, by rw [hg]; rfl⟩

/-- The members of `I₀` in the part at the stage zero of a test. -/
def zeroMembers (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) :
    Subobject (family P.carrier ⊗ zeroFamily Γ) :=
  SemidecidableUpper.members (P := fibres P) (sigma σ (𝒩.N ⊗ X)) (testsEquiv σ P Γ u)
    (zeroInclusion Γ ≫ stageIdeals I)

theorem factors_zeroMembers (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier)
    {V : Over (𝒩.N ⊗ X)} (a : V ⟶ family P.carrier) (y : V ⟶ zeroFamily Γ) :
    (zeroMembers u I).Factors (lift a y) ↔
      MemAt I a.left (y.left ≫ (zeroStage Γ).arrow) ∧
        Related (testRel σ u) a.left (y.left ≫ (zeroStage Γ).arrow) := by
  refine (SemidecidableUpper.factors_members (P := fibres P) _ _ _ a y).trans (and_congr ?_ ?_)
  · refine (iff_of_eq (congrArg (Ideal.Mem (fibres P) a) (Category.assoc _ _ _).symm)).trans ?_
    exact mem_stageIdeals I a (y ≫ zeroInclusion Γ)
  · exact (testAt_iff (testsEquiv σ P Γ u) a y).symm.trans ((exists_zeroTest u).choose_spec a y)

/-- The pairing at the stage zero, for a family over `Γ₀`. -/
theorem lower_existsOn_zero (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) :
    lower (existsOn (family P.carrier) (zeroMembers u I)) = zeroPart (pairingTruth u I) := by
  refine eq_of_holds fun T x => ?_
  refine (Slice.factors_lower_existsOn (zeroMembers u I) x (Φ := fun S a y =>
    MemAt I a (y ≫ (zeroStage Γ).arrow) ∧ Related (testRel σ u) a (y ≫ (zeroStage Γ).arrow))
    (fun V a y => factors_zeroMembers u I a y) fun S a y h => ?_).trans ?_
  · exact (family_eq h.1.stage h.1.base).symm.trans (Category.assoc _ _ _)
  · refine Iff.trans ?_ ((factors_zeroPart _ x).trans (at_pairing σ u I _)).symm
    simp only [Category.assoc]
    exact Iff.rfl

/-- The pairing with a test factors through `ΔΣ` in terms of its truth value. -/
theorem factors_pairing_iff (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) :
    (constSigma X 𝒩 σ).Factors (lift u I ≫ SemidecidableUpper.pairing (constSigma X 𝒩 σ) P) ↔
      Admissible (truthRepresentation X 𝒩 ρ) (constSigma X 𝒩 σ) (pairingTruth u I) := by
  rw [SemidecidableUpper.factors_pairing_iff, ← SemidecidableUpper.homEquiv_pairing]
  exact Iff.rfl

/-- The pairing at the stage zero factors through `Σ` in terms of the truth value. -/
theorem factors_zeroPairing_iff (u : Γ ⟶ Tests σ P) (I : Γ ⟶ (Ideal.obj P).carrier) :
    (sigma σ (𝒩.N ⊗ X)).Factors (lift (testsEquiv σ P Γ u) (zeroInclusion Γ ≫ stageIdeals I) ≫
      SemidecidableUpper.pairing (sigma σ (𝒩.N ⊗ X)) (fibres P)) ↔
        Admissible ρ σ (zeroPart (pairingTruth u I)) := by
  refine (SemidecidableUpper.factors_pairing_iff (P := fibres P) _ _ _).trans
    ((Slice.admissible_iff _).trans ?_)
  rw [← lower_existsOn_zero]
  exact Iff.rfl

/-- **Admission in the topos of trees** (Definition 34.21): the pairing of `I` factors through `ΔΣ`
for every test exactly when `I₀ ∈ J(P₀)` and `χ_{Iᵢ}(u r₀ᵢ) = χ_{I₀}(u)` for all `i` and `u`. -/
theorem admitted_iff (I : Γ ⟶ (Ideal.obj P).carrier) :
    ((internalSubmonad X 𝒩 ρ σ).locus P).Factors I ↔
      ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).Factors (zeroInclusion Γ ≫ stageIdeals I) ∧
      ∀ ⦃T : C⦄ (γ : T ⟶ Γ.total)
        (u : Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶ StageTests σ P),
          StagePairing σ I γ u ↔ InitialPairing σ I γ u := by
  have hint := Admitted.factors_iff (constSigma X 𝒩 σ) P I
  have hsl := Admitted.factors_iff (sigma σ (𝒩.N ⊗ X)) (fibres P) (zeroInclusion Γ ≫ stageIdeals I)
  -- the stage ideals of a reindexed family
  have hst : ∀ {Δ : InverseDiagram 𝒩 X} (e : Δ ⟶ Γ), stageIdeals (e ≫ I) =
      familyMap e ≫ stageIdeals I := fun e => Ideal.ext (fibres P) fun W d a => by
    rw [mem_stageIdeals, memAt_comp, ← Category.assoc, mem_stageIdeals]
    rfl
  constructor
  · intro h
    have h' := hint.mp h
    constructor
    · refine hsl.mpr fun V e u₀ => ?_
      -- extend the test to the free diagram on `V`
      let g : free V ⟶ Γ := extension (e ≫ zeroInclusion Γ)
      let i : zeroFamily (free V) ⟶ V := Over.homMk
        ((zeroStage (free V)).arrow ≫ (𝒩.below (overStage V)).arrow ≫ fst _ _) (by
          have hV : V.hom ≫ fst _ _ = 𝒩.zeroAt V.left := zeroFamily_stage e
          have hz : (zeroStage (free V)).arrow ≫ (free V).stage = 𝒩.zeroAt _ :=
            (factors_zeroStage _).mp (Subobject.factors_self _)
          change (_ ≫ _ ≫ _) ≫ V.hom = (zeroStage (free V)).arrow ≫ lift _ _
          rw [comp_lift, hz]
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, hV, 𝒩.comp_zeroAt, lift_fst]
          · rw [lift_snd, Category.assoc, Category.assoc, Category.assoc]
            rfl)
      let u : free V ⟶ Tests σ P := (testsEquiv σ P (free V)).symm (i ≫ u₀)
      have hu : testsEquiv σ P (free V) u = i ≫ u₀ := Equiv.apply_symm_apply _ _
      have hV : V.hom ≫ fst _ _ = 𝒩.zeroAt V.left := zeroFamily_stage e
      obtain ⟨j, hj⟩ := exists_zeroFamily (A := free V)
        (Over.homMk (freeUnit V) ((comp_lift _ _ _).trans (by
          have e₁ : freeUnit V ≫ (free V).stage = V.hom ≫ fst _ _ := by
            change freeUnit V ≫ (𝒩.below (overStage V)).arrow ≫ snd _ _ = _
            rw [← Category.assoc, freeUnit_arrow, lift_snd]
          have e₂ : freeUnit V ≫ (free V).base = V.hom ≫ snd _ _ := by
            change freeUnit V ≫ (𝒩.below (overStage V)).arrow ≫ fst _ _ ≫ V.hom ≫ snd _ _ = _
            rw [← Category.assoc, freeUnit_arrow, lift_fst_assoc, Category.id_comp]
          rw [e₁, e₂, ← comp_lift, lift_fst_snd, Category.comp_id])) : V ⟶ family (free V)) hV
      have hji : j ≫ i = 𝟙 V := Over.OverMorphism.ext (by
        have e₁ : j.left ≫ (zeroStage (free V)).arrow = freeUnit V :=
          congrArg CommaMorphism.left hj
        change j.left ≫ (zeroStage (free V)).arrow ≫ (𝒩.below (overStage V)).arrow ≫ fst _ _ = 𝟙 _
        rw [← Category.assoc, e₁, ← Category.assoc, freeUnit_arrow, lift_fst])
      have hgj : j ≫ zeroInclusion (free V) ≫ familyMap g = e ≫ zeroInclusion Γ := by
        rw [← Category.assoc, hj]
        exact Over.OverMorphism.ext (extension_unit _)
      have k₀ := (factors_zeroPairing_iff u (g ≫ I)).mpr
        ((admissible_iff _).mp ((factors_pairing_iff u (g ≫ I)).mp (h' g u))).1
      rw [hu, hst] at k₀
      have k₁ := holds_precomp k₀ j
      rw [SemidecidableUpper.comp_lift_pairing, ← Category.assoc j i, hji, Category.id_comp] at k₁
      have e₁ : j ≫ zeroInclusion (free V) ≫ familyMap g ≫ stageIdeals I =
          e ≫ zeroInclusion Γ ≫ stageIdeals I := by
        have := congrArg (· ≫ stageIdeals I) hgj
        simpa only [Category.assoc] using this
      rw [e₁] at k₁
      exact k₁
    · intro T γ u
      let W : Over (𝒩.N ⊗ X) := Over.mk (γ ≫ lift Γ.stage Γ.base)
      let γ' : W ⟶ family Γ := asFamily (A := Γ) γ _ rfl
      let g : free W ⟶ Γ := extension γ'
      let W₀ : Over (𝒩.N ⊗ X) := Over.mk ((γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base)
      let i : zeroFamily (free W) ⟶ W₀ := Over.homMk
        ((zeroStage (free W)).arrow ≫ (𝒩.below (overStage W)).arrow ≫ fst _ _) (by
          have hz : (zeroStage (free W)).arrow ≫ (free W).stage = 𝒩.zeroAt _ :=
            (factors_zeroStage _).mp (Subobject.factors_self _)
          have hr := res_zeroPoint γ
          change (_ ≫ _ ≫ _) ≫ (γ ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base =
            (zeroStage (free W)).arrow ≫ lift _ _
          rw [comp_lift, comp_lift, hr.stage, hr.base, comp_lift, hz, 𝒩.comp_zeroAt]
          congr 1
          change _ = (zeroStage (free W)).arrow ≫ (𝒩.below (overStage W)).arrow ≫ fst _ _ ≫
            (γ ≫ lift Γ.stage Γ.base) ≫ snd _ _
          rw [Category.assoc γ, lift_snd]
          simp only [Category.assoc])
      let u' : free W ⟶ Tests σ P := (testsEquiv σ P (free W)).symm (i ≫ u)
      have hu : testsEquiv σ P (free W) u' = i ≫ u := Equiv.apply_symm_apply _ _
      have k := (factors_pairing_iff u' (g ≫ I)).mp (h' g u')
      have k₀ := ((admissible_iff _).mp k).2 (res_zeroPoint (freeUnit W))
      obtain ⟨b, hb⟩ := exists_basePoint (freeUnit W)
      have hp := at_pairingTruth_iff u' (g ≫ I) (freeUnit W) b hb
      rw [hp.1, hp.2, hu] at k₀
      have hgu : freeUnit W ≫ g.arrow = γ := extension_unit γ'
      have hgu₀ : (freeUnit W ≫ (free W).zeroPoint) ≫ g.arrow = γ ≫ Γ.zeroPoint := by
        have k := g.natural (res_zeroPoint (freeUnit W))
        rw [hgu] at k
        exact k.unique (res_zeroPoint γ)
      have hbi : b.left ≫ i.left = 𝟙 T := by
        have e₁ : b.left ≫ (zeroStage (free W)).arrow = freeUnit W ≫ (free W).zeroPoint := hb
        change b.left ≫ (zeroStage (free W)).arrow ≫ (𝒩.below (overStage W)).arrow ≫ fst _ _ = 𝟙 _
        rw [← Category.assoc, e₁, ← Category.assoc,
          ((free_res W _ _ _).mp (res_zeroPoint (freeUnit W))).2, lift_fst, ← Category.assoc,
          freeUnit_arrow, lift_fst]
        rfl
      have ht : ∀ ⦃S : C⦄ (d : S ⟶ T) (a : S ⟶ P.carrier.total),
          TestAt σ (b ≫ i ≫ u) a d ↔ TestAt σ u a d := fun S d a => by
        rw [testAt_comp, testAt_comp, Category.assoc, hbi]
        exact iff_of_eq (congrArg (TestAt σ u a) (Category.comp_id d))
      simp only [StagePairing, InitialPairing, memAt_comp, ht, Category.assoc, hgu] at k₀
      simp only [← Category.assoc, hgu₀] at k₀
      simp only [Category.assoc] at k₀
      exact k₀
  · rintro ⟨h₀, h₁⟩
    refine hint.mpr fun D e u => ?_
    refine (factors_pairing_iff u (e ≫ I)).mpr ((admissible_iff _).mpr
      ⟨(factors_zeroPairing_iff u (e ≫ I)).mp ?_, fun T d d₀ hr => ?_⟩)
    · rw [hst]
      obtain ⟨f, hf⟩ : ∃ f : zeroFamily D ⟶ zeroFamily Γ,
          f ≫ zeroInclusion Γ = zeroInclusion D ≫ familyMap e :=
        exists_zeroFamily _ (zeroFamily_stage (𝟙 _))
      rw [← Category.assoc, ← hf, Category.assoc]
      exact hsl.mp h₀ f (testsEquiv σ P D u)
    · obtain rfl : d₀ = d ≫ D.zeroPoint := hr.unique (res_zeroPoint d)
      obtain ⟨g, hg⟩ := exists_basePoint d
      have hp := at_pairingTruth_iff u (e ≫ I) d g hg
      rw [hp.1, hp.2]
      have hd₀ : (d ≫ D.zeroPoint) ≫ e.arrow = (d ≫ e.arrow) ≫ Γ.zeroPoint :=
        (e.natural (res_zeroPoint d)).unique (res_zeroPoint _)
      -- the two descriptions of the base point agree
      have hbase : ((d ≫ e.arrow) ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base =
          (d ≫ D.zeroPoint) ≫ lift D.stage D.base := by
        rw [← hd₀, Category.assoc, comp_lift, Hom.stage, Hom.base]
      let c : Over.mk (((d ≫ e.arrow) ≫ Γ.zeroPoint) ≫ lift Γ.stage Γ.base) ⟶
          Over.mk ((d ≫ D.zeroPoint) ≫ lift D.stage D.base) :=
        Over.homMk (𝟙 T) ((Category.id_comp _).trans hbase.symm)
      have k := h₁ (d ≫ e.arrow) (c ≫ g ≫ testsEquiv σ P D u)
      have ht : ∀ ⦃S : C⦄ (s : S ⟶ T) (a : S ⟶ P.carrier.total),
          TestAt σ (c ≫ g ≫ testsEquiv σ P D u) a s ↔
            TestAt σ (g ≫ testsEquiv σ P D u) a s := fun S s a => by
        rw [testAt_comp]
        exact iff_of_eq (congrArg _ (Category.comp_id s))
      simp only [StagePairing, InitialPairing, ht] at k
      simp only [StagePairing, InitialPairing, memAt_comp]
      rw [← hd₀] at k
      simpa only [Category.assoc] using k

/-- **If `P₀` is a point, every ideal of the topos of trees is admitted**: inhabitedness makes the
pairing condition automatic. -/
theorem admitted_of_point
    (hP : ∀ ⦃T : C⦄ (a b : T ⟶ P.carrier.total), a ≫ P.carrier.stage = 𝒩.zeroAt T →
      b ≫ P.carrier.stage = 𝒩.zeroAt T → a ≫ P.carrier.base = b ≫ P.carrier.base → a = b)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    ((internalSubmonad X 𝒩 ρ σ).locus P).Factors I := by
  refine (admitted_iff I).mpr ⟨?_, fun T γ u => ⟨StagePairing.initial, fun h => ?_⟩⟩
  · obtain ⟨U, d, hd, a, ha⟩ := Ideal.inhabited (fibres P) (zeroInclusion Γ ≫ stageIdeals I)
    refine holds_of_cover d ?_
    have e : d ≫ zeroInclusion Γ ≫ stageIdeals I = a ≫ (Ideal.yoneda (fibres P)).arrow := by
      refine Ideal.ext (fibres P) fun W e b => ?_
      rw [← Category.assoc e a, Ideal.mem_yoneda]
      have hW : ∀ c : W ⟶ family P.carrier, c.left ≫ P.carrier.stage = 𝒩.zeroAt W.left := fun c =>
        (family_stage c).trans (zeroFamily_stage (e ≫ d))
      have hb : b = e ≫ a := Over.OverMorphism.ext (hP _ _ (hW b) (hW (e ≫ a)) (by
        rw [family_base, family_base]))
      rw [hb]
      exact iff_of_true (Ideal.mem_reindex (fibres P) ha e) ((fibres P).refl _)
    rw [e]
    exact (JSigma ρ σ (𝒩.N ⊗ X)).principal (fibres P) a
  · refine h.bind fun S e ⟨a₀, ha₀, hu⟩ => ?_
    refine ((memAt_isStageIdeal I).inhabited (e ≫ γ)).map fun S' e' ⟨a, ha⟩ => ⟨a, ?_, ?_⟩
    · rw [Category.assoc]
      exact ha
    · have hr := res_zeroPoint a
      have k : a ≫ P.carrier.zeroPoint = e' ≫ a₀ := by
        refine hP _ _ hr.stage ?_ ?_
        · have h₁ := (res_zeroPoint γ).stage
          rw [Category.assoc, ha₀.stage, Category.assoc e, h₁, 𝒩.comp_zeroAt, 𝒩.comp_zeroAt]
        · have h₁ := (res_zeroPoint γ).base
          rw [hr.base, ha.base, Category.assoc e', Category.assoc e' a₀, ha₀.base,
            Category.assoc e, Category.assoc e, h₁]
      rw [k]
      exact hu.comp e'

end Pairing

end InverseDiagram

end EffectiveDomainTheory
