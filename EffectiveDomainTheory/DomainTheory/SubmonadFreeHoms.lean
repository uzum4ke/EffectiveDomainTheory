import EffectiveDomainTheory.DomainTheory.SubmonadFunctionObjects
import EffectiveDomainTheory.PartialFunctions.HomObjects

/-!
# Free extension on hom-objects for a submonad (Theorem 12.2, used in Definition 36.7)

Let `D` be an ideal submonad, for instance `JΣ`, let `B` be an Ω-category and `X` an algebra.
Restriction along the unit `B → D B` is an isomorphism of Ω-categories

  `[D B, X] ≅ Mon(B, X)`   (`IdealSubmonad.freeHomIso`),

whose inverse sends a monotone family `g` to `I ↦ ⋁ {g(p) | p ∈ I}`
(`IdealSubmonad.extendValue_le`). As a map of Ω-categories it commutes with substitution in the
parameters. It is natural in `B` (`IdealSubmonad.extendValue_map`), and algebra morphisms commute
with the extension (`IdealSubmonad.extendValue_comp`): this is `f x^# = (f x)^#`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ) (B : OmegaCat ρ) (X Y : D.Algebra)

/-- The value `g(p)` of a family of monotone maps. -/
abbrev monotoneAt {P Q : OmegaCat ρ} (g : Γ ⟶ (OmegaCat.functorObject P Q).carrier)
    (p : Γ ⟶ P.carrier) : Γ ⟶ Q.carrier :=
  OmegaCat.evalAt p (g ≫ (OmegaCat.functorLocus P Q).arrow)

theorem comp_monotoneAt {P Q : OmegaCat ρ} (e : Δ ⟶ Γ)
    (g : Γ ⟶ (OmegaCat.functorObject P Q).carrier) (p : Γ ⟶ P.carrier) :
    e ≫ monotoneAt g p = monotoneAt (e ≫ g) (e ≫ p) := by
  rw [monotoneAt, OmegaCat.comp_evalAt, monotoneAt, Category.assoc]

theorem monotoneAt_mono {P Q : OmegaCat ρ} (g : Γ ⟶ (OmegaCat.functorObject P Q).carrier)
    {p q : Γ ⟶ P.carrier} (h : P.relates p q) : Q.relates (monotoneAt g p) (monotoneAt g q) := by
  have k := (OmegaCat.functorLocus_holds (g ≫ (OmegaCat.functorLocus P Q).arrow)).mp
    (Subobject.factors_comp_arrow g) (𝟙 Γ) p q h
  rwa [Category.id_comp] at k

/-- A family of monotone maps is determined by its values. -/
theorem monotoneAt_ext {P Q : OmegaCat ρ} {g g' : Γ ⟶ (OmegaCat.functorObject P Q).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      monotoneAt (e ≫ g) p = monotoneAt (e ≫ g') p) : g = g' := by
  apply (cancel_mono (OmegaCat.functorLocus P Q).arrow).mp
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  have k := h (snd P.carrier Γ) (fst P.carrier Γ)
  have hl (k : Γ ⟶ OmegaCat.FunctionSpace P Q) :
      lift (fst P.carrier Γ) (snd P.carrier Γ ≫ k) = P.carrier ◁ k := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [monotoneAt, OmegaCat.evalAt, Category.assoc, hl] using k

theorem monotone_relates {P Q : OmegaCat ρ} (g g' : Γ ⟶ (OmegaCat.functorObject P Q).carrier) :
    (OmegaCat.functorObject P Q).relates g g' ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Q.relates (monotoneAt (e ≫ g) p) (monotoneAt (e ≫ g') p) := by
  simpa only [monotoneAt, Category.assoc] using
    OmegaCat.pointwise_relates (OmegaCat.functorLocus P Q).arrow g g'

/-- A family of monotone maps from its values. -/
theorem exists_monotone_family {P Q : OmegaCat ρ} (h : P.carrier ⊗ Γ ⟶ Q.carrier)
    (hm : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p q : T ⟶ P.carrier), P.relates p q →
      Q.relates (lift p e ≫ h) (lift q e ≫ h)) :
    ∃ g : Γ ⟶ (OmegaCat.functorObject P Q).carrier, ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      monotoneAt (e ≫ g) p = lift p e ≫ h := by
  have hv : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      OmegaCat.evalAt p (e ≫ MonoidalClosed.curry h) = lift p e ≫ h := by
    intro T e p
    have k : (P.carrier ◁ MonoidalClosed.curry h) ≫ (ihom.ev P.carrier).app Q.carrier = h := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    calc lift p (e ≫ MonoidalClosed.curry h) ≫ (ihom.ev P.carrier).app Q.carrier
        = lift p e ≫ (P.carrier ◁ MonoidalClosed.curry h) ≫ (ihom.ev P.carrier).app Q.carrier := by
          rw [lift_whiskerLeft_assoc]
      _ = _ := by rw [k]
  have hf : (OmegaCat.functorLocus P Q).Factors (MonoidalClosed.curry h) :=
    (OmegaCat.functorLocus_holds _).mpr fun T e p q hpq => by
      rw [hv, hv]
      exact hm e p q hpq
  refine ⟨(OmegaCat.functorLocus P Q).factorThru _ hf, fun T e p => ?_⟩
  rw [monotoneAt, Category.assoc, Subobject.factorThru_arrow _ _ hf, hv]

/-- Evaluation `(p, g) ↦ g(p)`, with the map held fixed as a discrete parameter. -/
def monotoneEvaluation (P Q : OmegaCat ρ) :
    P.product (OmegaCat.discrete ρ (OmegaCat.functorObject P Q).carrier) ⟶ Q :=
  OmegaFunctor.ofArrow (monotoneAt (snd _ _) (fst _ _)) (by
    intro T p q h
    have h' := (OmegaCat.product_relates ..).mp h
    have he := (OmegaCat.discrete_relates ..).mp h'.2
    rw [comp_monotoneAt, comp_monotoneAt, ← he]
    exact monotoneAt_mono _ h'.1)

/-- `(I, g) ↦ g^#(I) = ⋁ {g(p) | p ∈ I}`. -/
def extendValue : (D.obj B).carrier ⊗ (OmegaCat.functorObject B X.A).carrier ⟶ X.A.carrier :=
  D.sliceArrow B _ ≫ (D.map (monotoneEvaluation B X.A)).arrow ≫ X.a.arrow

variable {B X Y}

/-- **The extension is the supremum of the values.** -/
theorem extendValue_le (I : Γ ⟶ (D.obj B).carrier)
    (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier) (z : Γ ⟶ X.A.carrier) :
    X.A.relates (lift I g ≫ D.extendValue B X) z ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ B.carrier),
      D.Mem B p (e ≫ I) → X.A.relates (monotoneAt (e ≫ g) p) (e ≫ z) := by
  rw [extendValue, ← Category.assoc (lift I g), D.push_sup_le]
  constructor
  · intro h T e p hp
    have hmem : D.Mem _ (lift p (e ≫ g)) (e ≫ (lift I g ≫ D.sliceArrow _ _)) := by
      rw [← Category.assoc e, comp_lift, D.mem_sliceArrow]
      simpa only [lift_fst, lift_snd, and_true] using hp
    have k := h e (lift p (e ≫ g)) hmem
    change X.A.relates (lift p (e ≫ g) ≫ monotoneAt (snd _ _) (fst _ _)) _ at k
    rwa [comp_monotoneAt, lift_fst, lift_snd] at k
  · intro h T e p hp
    rw [← Category.assoc e, comp_lift, D.mem_sliceArrow] at hp
    change X.A.relates (p ≫ monotoneAt (snd _ _) (fst _ _)) _
    rw [comp_monotoneAt, hp.2]
    exact h e (p ≫ fst _ _) hp.1

theorem extendValue_unit (p : Γ ⟶ B.carrier) (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier) :
    lift (p ≫ (D.unit B).arrow) g ≫ D.extendValue B X = monotoneAt g p := by
  apply D.algebra_separated X
  · refine (D.extendValue_le _ _ _).mpr fun T e q hq => ?_
    rw [← Category.assoc, D.mem_unit] at hq
    rw [comp_monotoneAt]
    exact monotoneAt_mono _ hq
  · have k := (D.extendValue_le (p ≫ (D.unit B).arrow) g _).mp (X.A.refl _) (𝟙 Γ) p (by
      rw [Category.id_comp, D.mem_unit]
      exact B.refl _)
    rwa [Category.id_comp, Category.id_comp] at k

variable (B X) in
theorem exists_restrictUnit : ∃ g : (D.functionObject (D.monad.free.obj B) X).carrier ⟶
      (OmegaCat.functorObject B X.A).carrier,
    ∀ ⦃T : C⦄ (f : T ⟶ (D.functionObject (D.monad.free.obj B) X).carrier) (p : T ⟶ B.carrier),
      monotoneAt (f ≫ g) p = D.valueAt (D.monad.free.obj B) X f (p ≫ (D.unit B).arrow) := by
  obtain ⟨g, hg⟩ := exists_monotone_family (P := B) (Q := X.A)
    (D.valueAt (D.monad.free.obj B) X (snd B.carrier _) (fst _ _ ≫ (D.unit B).arrow))
    fun T e p q hpq => by
      rw [comp_valueAt, comp_valueAt, lift_snd, lift_snd, lift_fst_assoc, lift_fst_assoc]
      have k := (OmegaCat.functorLocus_holds (e ≫ D.functionCode (D.monad.free.obj B) X)).mp
        (by rw [functionCode, ← Category.assoc]; exact Subobject.factors_comp_arrow _)
        (𝟙 T) _ _ ((D.unit B).map_rel hpq)
      rwa [Category.id_comp] at k
  refine ⟨g, fun T f p => ?_⟩
  rw [hg, comp_valueAt, lift_snd, lift_fst_assoc]

variable (B X) in
/-- Restriction along the unit. -/
def freeRestrict : D.functionObject (D.monad.free.obj B) X ⟶ OmegaCat.functorObject B X.A :=
  OmegaFunctor.ofArrow (D.exists_restrictUnit B X).choose
    fun T f g h => (monotone_relates _ _).mpr fun S e p => by
      have hs := (D.exists_restrictUnit B X).choose_spec
      rw [← Category.assoc, ← Category.assoc, hs, hs]
      exact (D.pointwise_iff _ _ f g).mp h e _

theorem monotoneAt_freeRestrict
    (f : Γ ⟶ (D.functionObject (D.monad.free.obj B) X).carrier) (p : Γ ⟶ B.carrier) :
    monotoneAt (f ≫ (D.freeRestrict B X).arrow) p =
      D.valueAt (D.monad.free.obj B) X f (p ≫ (D.unit B).arrow) :=
  (D.exists_restrictUnit B X).choose_spec f p

/-- The extension of a family of monotone maps, as a family of monotone maps. -/
theorem exists_extendCode (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier) :
    ∃ c : Γ ⟶ D.codes (D.monad.free.obj B) X,
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj B).carrier),
        monotoneAt (P := (D.monad.free.obj B).A) (Q := X.A) (e ≫ c) I =
          lift I (e ≫ g) ≫ D.extendValue B X := by
  have hv : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj B).carrier),
      lift I e ≫ (D.obj B).carrier ◁ g ≫ D.extendValue B X = lift I (e ≫ g) ≫ D.extendValue B X :=
    fun T e I => lift_whiskerLeft_assoc _ _ _ _
  obtain ⟨c, hc⟩ := exists_monotone_family (P := D.obj B) (Q := X.A)
    ((D.obj B).carrier ◁ g ≫ D.extendValue B X) fun T e I J hIJ => by
      rw [hv, hv]
      refine (D.extendValue_le _ _ _).mpr fun S d p hp => ?_
      exact (D.extendValue_le J (e ≫ g) _).mp (X.A.refl _) d p
        (D.mem_mono ((D.obj B).reindex d hIJ) hp)
  exact ⟨c, fun T e I => (hc e I).trans (hv e I)⟩

theorem evaluateSup_apply (𝓘 : Γ ⟶ (D.obj X.A).carrier) (c : Γ ⟶ D.codes X Y) :
    lift 𝓘 c ≫ D.evaluateSup X Y = monotoneAt (P := X.A) (Q := Y.A) c (𝓘 ≫ X.a.arrow) := by
  rw [evaluateSup, OmegaCat.comp_evalAt, lift_fst_assoc, lift_snd_assoc]

theorem supEvaluate_apply_le (𝓘 : Γ ⟶ (D.obj X.A).carrier) (c : Γ ⟶ D.codes X Y)
    (z : Γ ⟶ Y.A.carrier) : Y.A.relates (lift 𝓘 c ≫ D.supEvaluate X Y) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ X.A.carrier), D.Mem X.A I (e ≫ 𝓘) →
        Y.A.relates (monotoneAt (P := X.A) (Q := Y.A) (e ≫ c) I) (e ≫ z) := by
  refine (D.supEvaluate_le X Y 𝓘 c z).trans (forall₄_congr fun T e I _ => ?_)
  rw [monotoneAt, Category.assoc]

/-- The extended family consists of algebra morphisms. -/
theorem extendCode_mem {g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier}
    {c : Γ ⟶ D.codes (D.monad.free.obj B) X}
    (hc : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj B).carrier),
      monotoneAt (P := (D.monad.free.obj B).A) (Q := X.A) (e ≫ c) I =
        lift I (e ≫ g) ≫ D.extendValue B X) :
    (D.functionLocus (D.monad.free.obj B) X).Factors c := by
  refine (D.functionLocus_holds _ _ c).mpr fun T e 𝓘 => ?_
  have h₁ : lift 𝓘 (e ≫ c) ≫ D.evaluateSup (D.monad.free.obj B) X =
      lift (𝓘 ≫ (D.mult B).arrow) (e ≫ g) ≫ D.extendValue B X :=
    (D.evaluateSup_apply 𝓘 (e ≫ c)).trans (hc e (𝓘 ≫ (D.mult B).arrow))
  have key : ∀ z : T ⟶ X.A.carrier,
      X.A.relates (lift 𝓘 (e ≫ c) ≫ D.evaluateSup (D.monad.free.obj B) X) z ↔
        X.A.relates (lift 𝓘 (e ≫ c) ≫ D.supEvaluate (D.monad.free.obj B) X) z := by
    intro z
    rw [h₁, extendValue_le]
    refine Iff.trans ?_ (D.supEvaluate_apply_le 𝓘 (e ≫ c) z).symm
    constructor
    · intro h S d I hI
      rw [← Category.assoc]
      refine (congrArg (fun t => X.A.relates t (d ≫ z)) (hc (d ≫ e) I)).mpr ?_
      refine (D.extendValue_le _ _ _).mpr fun V b p hp => ?_
      have k' := h (b ≫ d) p (by
        rw [← Category.assoc, D.mem_mult]
        refine Locally.here ⟨b ≫ I, ?_, ?_⟩
        · rw [Category.id_comp, Category.assoc]
          exact D.mem_reindex hI b
        · rwa [Category.id_comp])
      simpa only [Category.assoc] using k'
    · intro h S d p hp
      rw [← Category.assoc, D.mem_mult] at hp
      obtain ⟨V, q, hq, I, hI, hpI⟩ := hp
      refine X.A.reflect q ?_
      have k := h (q ≫ d) I (by rwa [Category.assoc])
      rw [← Category.assoc] at k
      have k₂ := (congrArg (fun t => X.A.relates t ((q ≫ d) ≫ z)) (hc ((q ≫ d) ≫ e) I)).mp k
      have k₃ := (D.extendValue_le _ _ _).mp k₂ (𝟙 V) (q ≫ p) (by rwa [Category.id_comp])
      rw [Category.id_comp, Category.id_comp] at k₃
      rw [comp_monotoneAt]
      simpa only [Category.assoc] using k₃
  exact D.algebra_separated X ((key _).mpr (X.A.refl _)) ((key _).mp (X.A.refl _))

/-- The extension of a family of monotone maps, as a family of algebra morphisms. -/
theorem exists_extend (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier) :
    ∃ f : Γ ⟶ (D.functionObject (D.monad.free.obj B) X).carrier,
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (I : T ⟶ (D.obj B).carrier),
        D.valueAt (D.monad.free.obj B) X (e ≫ f) I = lift I (e ≫ g) ≫ D.extendValue B X := by
  obtain ⟨c, hc⟩ := D.exists_extendCode g
  have hf := D.extendCode_mem hc
  refine ⟨(D.functionLocus _ X).factorThru c hf, fun T e I => ?_⟩
  rw [← hc e I, valueAt, functionCode, Category.assoc, monotoneAt, Category.assoc,
    Subobject.factorThru_arrow_assoc _ _ hf]

variable (B X) in
/-- **Free extension is an isomorphism of hom-objects**: `[D B, X] ≅ Mon(B, X)`. -/
def freeHomIso : D.functionObject (D.monad.free.obj B) X ≅ OmegaCat.functorObject B X.A :=
  OmegaCat.isoOfSection (D.freeRestrict B X)
    (OmegaCat.pointwise_separated (D.algebra_separated X) (D.functionCode _ X))
    (D.exists_extend (𝟙 _)).choose
    (monotoneAt_ext fun T e p => by
      rw [← Category.assoc, monotoneAt_freeRestrict, (D.exists_extend (𝟙 _)).choose_spec,
        extendValue_unit])
    fun T f g h => (D.pointwise_iff _ _ f g).mpr fun S e I => by
      have hI : I = (I ≫ (D.map (D.unit B)).arrow) ≫ (D.mult B).arrow := by
        rw [Category.assoc]
        exact (Category.comp_id I).symm.trans
          (congrArg (fun k : D.obj B ⟶ D.obj B => I ≫ k.arrow) (D.monad.right_unit B)).symm
      rw [hI]
      refine (D.evaluate_sup_le (D.monad.free.obj B) X (I ≫ (D.map (D.unit B)).arrow) (e ≫ f)
        _).mpr fun V d J hJ => ?_
      have hJ' : D.Mem (D.obj B) J ((d ≫ I) ≫ (D.map (D.unit B)).arrow) := by
        rwa [Category.assoc]
      rw [D.mem_map] at hJ'
      obtain ⟨W, q, hq, p, hp, hJp⟩ := hJ'
      refine X.A.reflect q ?_
      have mono : ∀ {W : C} (k : W ⟶ (D.functionObject (D.monad.free.obj B) X).carrier)
          {J J' : W ⟶ (D.obj B).carrier}, (D.obj B).relates J J' →
          X.A.relates (D.valueAt (D.monad.free.obj B) X k J)
            (D.valueAt (D.monad.free.obj B) X k J') := by
        intro W k J J' hJ
        have k' := (OmegaCat.functorLocus_holds (k ≫ D.functionCode (D.monad.free.obj B) X)).mp
          (by rw [functionCode, ← Category.assoc]; exact Subobject.factors_comp_arrow _)
          (𝟙 W) _ _ hJ
        rwa [Category.id_comp] at k'
      rw [comp_valueAt, comp_valueAt]
      refine X.A.trans (mono _ hJp) ?_
      have k := (monotone_relates _ _).mp h (q ≫ d ≫ e) p
      have hr : ∀ f' : T ⟶ (D.functionObject (D.monad.free.obj B) X).carrier,
          monotoneAt ((q ≫ d ≫ e) ≫ f' ≫ (D.freeRestrict B X).arrow) p =
            D.valueAt (D.monad.free.obj B) X ((q ≫ d ≫ e) ≫ f') (p ≫ (D.unit B).arrow) :=
        fun f' => (congrArg (fun t => monotoneAt t p) (Category.assoc _ _ _).symm).trans
          (D.monotoneAt_freeRestrict _ _)
      rw [hr, hr] at k
      refine X.A.trans (by simpa only [Category.assoc] using k) ?_
      have hle : (D.obj B).relates (p ≫ (D.unit B).arrow) (q ≫ d ≫ I) := by
        rw [D.unit_relates]
        exact hp
      have k₂ := mono (q ≫ d ≫ e ≫ g) hle
      rw [← hI]
      simpa only [Category.assoc, comp_valueAt] using k₂

theorem freeHomIso_hom : (D.freeHomIso B X).hom = D.freeRestrict B X := rfl

/-- The value of the extension `g^#`. -/
theorem valueAt_extend (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier)
    (I : Γ ⟶ (D.obj B).carrier) :
    D.valueAt (D.monad.free.obj B) X (g ≫ (D.freeHomIso B X).inv.arrow) I =
      lift I g ≫ D.extendValue B X := by
  refine ((D.exists_extend (𝟙 _)).choose_spec g I).trans ?_
  rw [Category.comp_id]

/-- The extension `g^#(I)` is the least upper bound of the values `g(p)`, `p ∈ I`. -/
theorem valueAt_extend_le (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier)
    (I : Γ ⟶ (D.obj B).carrier) (z : Γ ⟶ X.A.carrier) :
    X.A.relates (D.valueAt (D.monad.free.obj B) X (g ≫ (D.freeHomIso B X).inv.arrow) I) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ B.carrier), D.Mem B p (e ≫ I) →
        X.A.relates (monotoneAt (e ≫ g) p) (e ≫ z) := by
  rw [valueAt_extend, extendValue_le]

/-- **Naturality in the poset**: `(g ∘ m)^# = g^# ∘ D m`. -/
theorem extendValue_map {B' : OmegaCat ρ} (m : B' ⟶ B) (I : Γ ⟶ (D.obj B').carrier)
    (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier)
    (g' : Γ ⟶ (OmegaCat.functorObject B' X.A).carrier)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ B'.carrier),
      monotoneAt (e ≫ g') p = monotoneAt (e ≫ g) (p ≫ m.arrow)) :
    lift (I ≫ (D.map m).arrow) g ≫ D.extendValue B X = lift I g' ≫ D.extendValue B' X := by
  have key : ∀ z : Γ ⟶ X.A.carrier,
      X.A.relates (lift (I ≫ (D.map m).arrow) g ≫ D.extendValue B X) z ↔
        X.A.relates (lift I g' ≫ D.extendValue B' X) z := by
    intro z
    rw [extendValue_le, extendValue_le]
    constructor
    · intro k T e p hp
      rw [h]
      refine k e _ ?_
      rw [← Category.assoc]
      exact D.mem_map_of_mem m hp
    · intro k T e p hp
      rw [← Category.assoc, D.mem_map] at hp
      obtain ⟨V, q, hq, p', hp', hle⟩ := hp
      refine X.A.reflect q ?_
      have k' := k (q ≫ e) p' (by rwa [Category.assoc])
      rw [h] at k'
      rw [comp_monotoneAt, ← Category.assoc, ← Category.assoc]
      exact X.A.trans (monotoneAt_mono _ hle) k'
  exact D.algebra_separated X ((key _).mpr (X.A.refl _)) ((key _).mp (X.A.refl _))

/-- **`f x^# = (f x)^#`** for every algebra morphism `f`. -/
theorem extendValue_comp (f : X ⟶ Y) (I : Γ ⟶ (D.obj B).carrier)
    (g : Γ ⟶ (OmegaCat.functorObject B X.A).carrier)
    (g' : Γ ⟶ (OmegaCat.functorObject B Y.A).carrier)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ B.carrier),
      monotoneAt (e ≫ g') p = monotoneAt (e ≫ g) p ≫ f.f.arrow) :
    (lift I g ≫ D.extendValue B X) ≫ f.f.arrow = lift I g' ≫ D.extendValue B Y := by
  have hf : (D.map f.f).arrow ≫ Y.a.arrow = X.a.arrow ≫ f.f.arrow :=
    congrArg OmegaFunctor.arrow f.h
  have key : ∀ z : Γ ⟶ Y.A.carrier,
      Y.A.relates ((lift I g ≫ D.extendValue B X) ≫ f.f.arrow) z ↔
        Y.A.relates (lift I g' ≫ D.extendValue B Y) z := by
    intro z
    have e₁ : (lift I g ≫ D.extendValue B X) ≫ f.f.arrow =
        ((lift I g ≫ D.sliceArrow B _) ≫ (D.map (monotoneEvaluation B X.A ≫ f.f)).arrow) ≫
          Y.a.arrow := by
      rw [D.map_comp, OmegaFunctor.arrow_comp]
      simp only [extendValue, Category.assoc]
      rw [hf]
    rw [e₁, Category.assoc, D.push_sup_le, extendValue_le]
    constructor
    · intro k T e p hp
      have hmem : D.Mem _ (lift p (e ≫ g)) (e ≫ (lift I g ≫ D.sliceArrow _ _)) := by
        rw [← Category.assoc e, comp_lift, D.mem_sliceArrow]
        simpa only [lift_fst, lift_snd, and_true] using hp
      have k := k e (lift p (e ≫ g)) hmem
      change Y.A.relates (lift p (e ≫ g) ≫ monotoneAt (snd _ _) (fst _ _) ≫ f.f.arrow) _ at k
      rwa [← Category.assoc, comp_monotoneAt, lift_fst, lift_snd, ← h] at k
    · intro k T e p hp
      rw [← Category.assoc e, comp_lift, D.mem_sliceArrow] at hp
      change Y.A.relates (p ≫ monotoneAt (snd _ _) (fst _ _) ≫ f.f.arrow) _
      rw [← Category.assoc, comp_monotoneAt, hp.2, ← h]
      exact k e (p ≫ fst _ _) hp.1
  exact D.algebra_separated Y ((key _).mpr (Y.A.refl _)) ((key _).mp (Y.A.refl _))

end EffectiveDomainTheory.IdealSubmonad
