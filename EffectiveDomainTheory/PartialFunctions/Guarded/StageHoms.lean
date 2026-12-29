import EffectiveDomainTheory.DomainTheory.SubmonadFreeHoms
import EffectiveDomainTheory.PartialFunctions.Guarded.ConstantAlgebras
import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryAlgebras
import EffectiveDomainTheory.PartialFunctions.Guarded.HistoryHoms

/-!
# The stages of `Hist X` as hom-objects (Definition 36.7)

The posets `T_n = {0, …, n}` form a family over `N × X` (`InverseDiagram.segments`). Uniformly in
the stage and the base point,

  `C_n D ≅ Mon(T_n, D)`       (`InverseDiagram.stageIso`),
  `C_n K ≅ [J T_n, K]_Σ`      (`InverseDiagram.stageHomIso`),

for a separated poset `D` and an algebra `K`. The second is free extension on hom-objects in the
slice over `N × X`, where `K` is the constant family. The extension of a prefix `a` sends an ideal
`I` of `T_n` to the least upper bound of the entries `a_i`, `i ∈ I`
(`InverseDiagram.extensionValue_le`). Restriction is precomposition with `J(T_m ⊆ T_n)`
(`InverseDiagram.extensionValue_restrict`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic NumeralObject Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}

namespace InverseDiagram

/-! ## Elements of the constant family -/

section Values

variable {A : C} {V W : Over (𝒩.N ⊗ X)}

/-- The value of an element of the constant family. -/
def valOf (p : W ⟶ family (const X 𝒩 A)) : W.left ⟶ A := p.left ≫ constVal X 𝒩 A

/-- The element of the constant family with a given value. -/
def constAt (W : Over (𝒩.N ⊗ X)) (d : W.left ⟶ A) : W ⟶ family (const X 𝒩 A) :=
  toFamily (constElement (W.hom ≫ fst _ _) (W.hom ≫ snd _ _) d) (constElement_stage _ _ _)
    (constElement_base _ _ _)

theorem valOf_constAt (d : W.left ⟶ A) : valOf (constAt W d) = d := constElement_val _ _ _

theorem comp_valOf (e : V ⟶ W) (p : W ⟶ family (const X 𝒩 A)) :
    valOf (e ≫ p) = e.left ≫ valOf p := Category.assoc _ _ _

theorem valOf_ext {p q : W ⟶ family (const X 𝒩 A)} (h : valOf p = valOf q) : p = q := by
  exact Over.OverMorphism.ext (const_ext ((family_stage p).trans (family_stage q).symm)
    ((family_base p).trans (family_base q).symm) h)

theorem constants_relates (p q : W ⟶ family (const X 𝒩 D.carrier)) :
    (fibres (constants X 𝒩 D)).relates p q ↔ D.relates (valOf p) (valOf q) := by
  refine (fibres_relates (constants X 𝒩 D) p q).trans ((below_constants _ _).trans ?_)
  exact ⟨fun h => h.2.2, fun h => ⟨(family_stage p).trans (family_stage q).symm,
    (family_base p).trans (family_base q).symm, h⟩⟩

end Values

/-! ## The family of the posets `T_n` -/

section Segments

variable (X 𝒩) in
/-- `{(n, i, x) | i ≤ n}`. -/
def segmentLocus : Subobject (family (const X 𝒩 𝒩.N)) :=
  raise (pull (lift (constVal X 𝒩 𝒩.N) (const X 𝒩 𝒩.N).stage) 𝒩.le)

variable (ρ X 𝒩) in
/-- **The family of the posets `T_n`** over `N × X`. -/
def segments : OmegaCat (rho ρ (𝒩.N ⊗ X)) :=
  (fibres (constants X 𝒩 (𝒩.ordered ρ))).induced (segmentLocus X 𝒩).arrow

variable {V W : Over (𝒩.N ⊗ X)}

/-- The numeral of an element of `T_n`. -/
def segIndex (p : W ⟶ (segments ρ X 𝒩).carrier) : W.left ⟶ 𝒩.N :=
  valOf ((p : W ⟶ (segmentLocus X 𝒩 : Over (𝒩.N ⊗ X))) ≫ (segmentLocus X 𝒩).arrow)

theorem comp_segIndex (e : V ⟶ W) (p : W ⟶ (segments ρ X 𝒩).carrier) :
    e.left ≫ segIndex p = segIndex (e ≫ p) :=
  (comp_valOf _ _).symm.trans (congrArg valOf (Category.assoc _ _ _).symm)

theorem segIndex_le (p : W ⟶ (segments ρ X 𝒩).carrier) :
    𝒩.le.Factors (lift (segIndex p) (W.hom ≫ fst _ _)) := by
  let q : W ⟶ family (const X 𝒩 𝒩.N) :=
    (p : W ⟶ (segmentLocus X 𝒩 : Over (𝒩.N ⊗ X))) ≫ (segmentLocus X 𝒩).arrow
  have h : (segmentLocus X 𝒩).Factors q := Subobject.factors_comp_arrow _
  rw [segmentLocus, factors_raise, holds_pull, comp_lift] at h
  rwa [family_stage q] at h

theorem factors_segment {i : W.left ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i (W.hom ≫ fst _ _))) :
    (segmentLocus X 𝒩).Factors (constAt W i) := by
  rw [segmentLocus, factors_raise, holds_pull, comp_lift]
  have e₁ : (constAt W i).left ≫ constVal X 𝒩 𝒩.N = i := constElement_val _ _ _
  have e₂ : (constAt W i).left ≫ (const X 𝒩 𝒩.N).stage = W.hom ≫ fst _ _ :=
    constElement_stage _ _ _
  rwa [e₁, e₂]

variable (ρ) in
/-- The element `i ≤ n` of `T_n`. -/
def segAt (i : W.left ⟶ 𝒩.N) (h : 𝒩.le.Factors (lift i (W.hom ≫ fst _ _))) :
    W ⟶ (segments ρ X 𝒩).carrier := (segmentLocus X 𝒩).factorThru (constAt W i) (factors_segment h)

theorem segIndex_segAt (i : W.left ⟶ 𝒩.N) (h) : segIndex (segAt ρ (X := X) i h) = i := by
  rw [segIndex, segAt, Subobject.factorThru_arrow, valOf_constAt]

theorem seg_ext {p q : W ⟶ (segments ρ X 𝒩).carrier} (h : segIndex p = segIndex q) : p = q :=
  (cancel_mono (segmentLocus X 𝒩).arrow).mp (valOf_ext h)

theorem segAt_segIndex (p : W ⟶ (segments ρ X 𝒩).carrier) (h) : segAt ρ (segIndex p) h = p :=
  seg_ext (segIndex_segAt _ _)

theorem comp_segAt (e : V ⟶ W) (i : W.left ⟶ 𝒩.N) (h) (h') :
    e ≫ segAt ρ (X := X) i h = segAt ρ (e.left ≫ i) h' :=
  seg_ext (by rw [← comp_segIndex, segIndex_segAt, segIndex_segAt])

/-- The order of `T_n` is the usual order. -/
theorem segments_relates (p q : W ⟶ (segments ρ X 𝒩).carrier) :
    (segments ρ X 𝒩).relates p q ↔ 𝒩.le.Factors (lift (segIndex p) (segIndex q)) := by
  refine (OmegaCat.induced_relates _ _ p q).trans ?_
  exact (constants_relates (D := 𝒩.ordered ρ) _ _).trans (ordered_relates _ _)

end Segments

/-! ## `C_n D ≅ Mon(T_n, D)` -/

section Stages

variable [∀ S : C, MonoidalClosed (Over S)]

/-- The value of a family of monotone maps on `T_n` at `i ≤ n`. -/
abbrev stageValue {W : Over (𝒩.N ⊗ X)}
    (g : W ⟶ (OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D))).carrier)
    (p : W ⟶ (segments ρ X 𝒩).carrier) : W.left ⟶ D.carrier :=
  valOf (IdealSubmonad.monotoneAt (P := segments ρ X 𝒩) (Q := fibres (constants X 𝒩 D)) g p)

theorem comp_stageValue {V W : Over (𝒩.N ⊗ X)} (e : V ⟶ W)
    (g : W ⟶ (OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D))).carrier)
    (p : W ⟶ (segments ρ X 𝒩).carrier) :
    e.left ≫ stageValue g p = stageValue (e ≫ g) (e ≫ p) :=
  (comp_valOf _ _).symm.trans (congrArg valOf (IdealSubmonad.comp_monotoneAt _ _ _))

/-- The prefix of an element of the family of stages. -/
abbrev stagePrefix {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family (historyDiagram X 𝒩 D)) :
    W.left ⟶ 𝒩.Prefix D := prefixOf a.left

variable (X 𝒩 D) in
/-- A prefix of length `n` is a monotone map on `T_n`. -/
theorem exists_stageTerms : ∃ g : family (historyDiagram X 𝒩 D) ⟶
      (OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D))).carrier,
    ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family (historyDiagram X 𝒩 D))
      (p : W ⟶ (segments ρ X 𝒩).carrier),
        stageValue (a ≫ g) p = entry (stagePrefix a) (segIndex p) := by
  let B := (segments ρ X 𝒩).carrier
  let H := family (historyDiagram X 𝒩 D)
  let h : B ⊗ H ⟶ family (const X 𝒩 D.carrier) :=
    constAt _ (entry (stagePrefix (snd B H)) (segIndex (fst B H)))
  have hh : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ H) (p : W ⟶ B),
      valOf (lift p a ≫ h) = entry (stagePrefix a) (segIndex p) := by
    intro W a p
    rw [comp_valOf, valOf_constAt, comp_entry, comp_prefixOf]
    have e₁ : (lift p a).left ≫ (snd B H).left = a.left :=
      congrArg CommaMorphism.left (lift_snd p a)
    have e₂ : (lift p a).left ≫ segIndex (fst B H) = segIndex p :=
      (comp_segIndex _ _).trans (congrArg segIndex (lift_fst p a))
    exact congrArg₂ (fun b i => entry (prefixOf (X := X) b) i) e₁ e₂
  obtain ⟨g, hg⟩ := IdealSubmonad.exists_monotone_family (P := segments ρ X 𝒩)
    (Q := fibres (constants X 𝒩 D)) h fun W a p q hpq => by
      refine (constants_relates _ _).mpr ?_
      rw [hh, hh]
      exact entry_mono _ ((segments_relates p q).mp hpq)
  exact ⟨g, fun W a p => (congrArg valOf (hg a p)).trans (hh a p)⟩

variable (X 𝒩 D) in
/-- The monotone map `T_n → D` of a prefix of length `n`. -/
def stageTerms : fibres (histories X 𝒩 D) ⟶
    OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D)) :=
  OmegaFunctor.ofArrow (P := fibres (histories X 𝒩 D)) (exists_stageTerms X 𝒩 D).choose
    fun W a b h => (IdealSubmonad.monotone_relates _ _).mpr fun V e p => by
      have hs := (exists_stageTerms X 𝒩 D).choose_spec
      refine (constants_relates _ _).mpr ?_
      rw [← Category.assoc, ← Category.assoc]
      refine (congrArg₂ D.relates (hs (e ≫ a) p) (hs (e ≫ b) p)).mpr ?_
      have k := ((below_histories _ _).mp ((fibres_relates (histories X 𝒩 D) a b).mp h)).2.2
        e.left (segIndex p)
      rwa [comp_prefixOf, comp_prefixOf] at k

theorem stageTerms_app {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family (historyDiagram X 𝒩 D))
    (p : W ⟶ (segments ρ X 𝒩).carrier) :
    stageValue (a ≫ (stageTerms X 𝒩 D).arrow) p = entry (stagePrefix a) (segIndex p) :=
  (exists_stageTerms X 𝒩 D).choose_spec a p

variable (X 𝒩 D) in
theorem exists_stageSection : ∃ s : (OmegaCat.functorObject (segments ρ X 𝒩)
    (fibres (constants X 𝒩 D))).carrier ⟶ family (historyDiagram X 𝒩 D),
      s ≫ (stageTerms X 𝒩 D).arrow = 𝟙 _ := by
  let M := (OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D))).carrier
  let n : M.left ⟶ 𝒩.N := M.hom ≫ fst _ _
  -- the generic element of `T_n`, over the generic monotone map
  let W : Over (𝒩.N ⊗ X) := Over.mk (snd 𝒩.N M.left ≫ M.hom)
  let g : W ⟶ M := Over.homMk (snd 𝒩.N M.left) rfl
  let i : W.left ⟶ 𝒩.N := lift (fst 𝒩.N M.left) (snd 𝒩.N M.left ≫ n) ≫ 𝒩.min ρ
  have hi : 𝒩.le.Factors (lift i (W.hom ≫ fst _ _)) := by
    have k := 𝒩.min_le_right ρ (fst 𝒩.N M.left) (snd 𝒩.N M.left ≫ n)
    have e : W.hom ≫ fst _ _ = snd 𝒩.N M.left ≫ n := Category.assoc _ _ _
    rwa [e]
  let a : 𝒩.N ⊗ M.left ⟶ D.carrier := stageValue g (segAt ρ i hi)
  have ha : ∀ {V : Over (𝒩.N ⊗ X)} (e : V ⟶ M) (p : V ⟶ (segments ρ X 𝒩).carrier),
      lift (segIndex p) e.left ≫ a = stageValue e p := by
    intro V e p
    let k : V ⟶ W := Over.homMk (lift (segIndex p) e.left)
      ((lift_snd_assoc _ _ _).trans (Over.w e))
    have k₁ : k ≫ g = e := Over.OverMorphism.ext (lift_snd _ _)
    have k₂ : k ≫ segAt ρ i hi = p := seg_ext (by
      rw [← comp_segIndex, segIndex_segAt]
      change lift (segIndex p) e.left ≫ lift (fst _ _) (snd _ _ ≫ n) ≫ 𝒩.min ρ = _
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, ← Category.assoc, Over.w e]
      exact 𝒩.min_of_le ρ (segIndex_le p))
    refine (comp_stageValue k g (segAt ρ i hi)).trans ?_
    rw [k₁, k₂]
  obtain ⟨w, hl, he⟩ := exists_prefix (D := D) n a fun T e j j' hj hj' => by
    let V : Over (𝒩.N ⊗ X) := Over.mk (e ≫ M.hom)
    let e' : V ⟶ M := Over.homMk e rfl
    have h₂ : 𝒩.le.Factors (lift j' (V.hom ≫ fst _ _)) := by
      change 𝒩.le.Factors (lift j' ((e ≫ M.hom) ≫ fst _ _))
      rwa [Category.assoc]
    have h₁ : 𝒩.le.Factors (lift j (V.hom ≫ fst _ _)) := 𝒩.le_trans hj h₂
    have k₁ := ha e' (segAt ρ (W := V) j h₁)
    have k₂ := ha e' (segAt ρ (W := V) j' h₂)
    rw [segIndex_segAt] at k₁ k₂
    refine (congrArg₂ D.relates k₁ k₂).mpr ((constants_relates _ _).mp
      (IdealSubmonad.monotoneAt_mono (P := segments ρ X 𝒩) e' ?_))
    rw [segments_relates, segIndex_segAt, segIndex_segAt]
    exact hj
  let s : M ⟶ family (historyDiagram X 𝒩 D) := toFamily (atPrefix w (M.hom ≫ snd _ _))
    ((atPrefix_stage _ _).trans hl) (atPrefix_base _ _)
  refine ⟨s, IdealSubmonad.monotoneAt_ext fun V e p => valOf_ext ?_⟩
  rw [← Category.assoc]
  refine (stageTerms_app (e ≫ s) p).trans ?_
  have e₁ : stagePrefix (e ≫ s) = e.left ≫ w := by
    refine (comp_prefixOf _ _).symm.trans ?_
    exact congrArg (e.left ≫ ·) (prefixOf_atPrefix _ _)
  have hp : 𝒩.le.Factors (lift (segIndex p) (e.left ≫ n)) := by
    have k := segIndex_le p
    rwa [← Over.w e, Category.assoc] at k
  rw [e₁, he e.left (segIndex p) hp, ha, Category.comp_id]

variable (X 𝒩) in
/-- **`C_n D ≅ Mon(T_n, D)`**, uniformly in the stage and the base point. -/
def stageIso (h : D.IsSeparated) : fibres (histories X 𝒩 D) ≅
    OmegaCat.functorObject (segments ρ X 𝒩) (fibres (constants X 𝒩 D)) :=
  OmegaCat.isoOfSection (stageTerms X 𝒩 D) (separated_fibres (separated_histories h))
    (exists_stageSection X 𝒩 D).choose (exists_stageSection X 𝒩 D).choose_spec
    fun W a b hle => by
      refine (fibres_relates (histories X 𝒩 D) a b).mpr ((below_histories _ _).mpr ?_)
      have hs : a.left ≫ (historyDiagram X 𝒩 D).stage = W.hom ≫ fst _ _ :=
        family_stage (A := historyDiagram X 𝒩 D) a
      have hs' : b.left ≫ (historyDiagram X 𝒩 D).stage = W.hom ≫ fst _ _ :=
        family_stage (A := historyDiagram X 𝒩 D) b
      refine ⟨hs.trans hs'.symm, (family_base (A := historyDiagram X 𝒩 D) a).trans
        (family_base (A := historyDiagram X 𝒩 D) b).symm, fun T e i => ?_⟩
      · have hla : (e ≫ prefixOf a.left) ≫ 𝒩.len D = e ≫ W.hom ≫ fst _ _ := by
          rw [Category.assoc, prefixOf_len, hs]
        have hlb : (e ≫ prefixOf b.left) ≫ 𝒩.len D = e ≫ W.hom ≫ fst _ _ := by
          rw [Category.assoc, prefixOf_len, hs']
        let V : Over (𝒩.N ⊗ X) := Over.mk (e ≫ W.hom)
        let e' : V ⟶ W := Over.homMk e rfl
        have hj : 𝒩.le.Factors (lift (lift i (e ≫ W.hom ≫ fst _ _) ≫ 𝒩.min ρ)
            (V.hom ≫ fst _ _)) := by
          have k := 𝒩.min_le_right ρ i (e ≫ W.hom ≫ fst _ _)
          change 𝒩.le.Factors (lift _ ((e ≫ W.hom) ≫ fst _ _))
          rwa [Category.assoc]
        have k := (constants_relates _ _).mp ((IdealSubmonad.monotone_relates _ _).mp hle e'
          (segAt ρ (W := V) _ hj))
        have hc : ∀ (c : W ⟶ family (historyDiagram X 𝒩 D)) (p : V ⟶ (segments ρ X 𝒩).carrier),
            stageValue (e' ≫ c ≫ (stageTerms X 𝒩 D).arrow) p =
              entry (stagePrefix (e' ≫ c)) (segIndex p) := fun c p =>
          (congrArg (stageValue · p) (Category.assoc _ _ _).symm).trans
            (stageTerms_app (e' ≫ c) p)
        have k' := (congrArg₂ D.relates (hc a _) (hc b _)).mp k
        rw [segIndex_segAt] at k'
        rw [← entry_min (e ≫ prefixOf a.left), ← entry_min (e ≫ prefixOf b.left), hla, hlb,
          comp_prefixOf, comp_prefixOf]
        exact k'

end Stages

/-! ## `C_n K ≅ [J T_n, K]_Σ` -/

section Algebras

variable [∀ S : C, MonoidalClosed (Over S)] (X 𝒩) (K : (Admitted.submonad ρ σ).Algebra)

/-- The constant family `K` over `N × X`, as an algebra. -/
abbrev constantFamily : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra := (constantAlgebra X 𝒩 K).algebra

/-- The family of the free algebras `J T_n`. -/
abbrev freeSegments (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (𝒩 : NumeralObject C)
    (X : C) : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra :=
  (JSigma ρ σ (𝒩.N ⊗ X)).monad.free.obj (segments ρ X 𝒩)

/-- **`C_n K ≅ [J T_n, K]_Σ`**, uniformly in the stage and the base point. -/
def stageHomIso : fibres (histories X 𝒩 K.A) ≅
    (JSigma ρ σ (𝒩.N ⊗ X)).functionObject (freeSegments ρ σ 𝒩 X) (constantFamily X 𝒩 K) :=
  stageIso X 𝒩 ((Admitted.submonad ρ σ).algebra_separated K) ≪≫
    ((JSigma ρ σ (𝒩.N ⊗ X)).freeHomIso (segments ρ X 𝒩) (constantFamily X 𝒩 K)).symm

variable {X 𝒩 K} {W : Over (𝒩.N ⊗ X)}

theorem stageHomIso_app (a : W ⟶ family (historyDiagram X 𝒩 K.A)) :
    a ≫ (stageHomIso X 𝒩 K).hom.arrow = (a ≫ (stageTerms X 𝒩 K.A).arrow) ≫
      ((JSigma ρ σ (𝒩.N ⊗ X)).freeHomIso (segments ρ X 𝒩) (constantFamily X 𝒩 K)).inv.arrow :=
  (Category.assoc _ _ _).symm

/-- The value `a^#(I)` of the extension of a prefix `a` at an ideal `I` of `T_n`. -/
def extensionValue (a : W ⟶ family (historyDiagram X 𝒩 K.A))
    (I : W ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier) : W.left ⟶ K.A.carrier :=
  valOf ((JSigma ρ σ (𝒩.N ⊗ X)).valueAt (freeSegments ρ σ 𝒩 X) (constantFamily X 𝒩 K)
    (a ≫ (stageHomIso X 𝒩 K).hom.arrow) I)

/-- **The value `a^#(I)`** is the least upper bound of the entries `a_i`, `i ∈ I`. -/
theorem extensionValue_le (a : W ⟶ family (historyDiagram X 𝒩 K.A))
    (I : W ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier)
    (z : W.left ⟶ K.A.carrier) : K.A.relates (extensionValue a I) z ↔
      ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W) (p : V ⟶ (segments ρ X 𝒩).carrier),
        (JSigma ρ σ (𝒩.N ⊗ X)).Mem (segments ρ X 𝒩) p (e ≫ I) →
          K.A.relates (entry (stagePrefix (e ≫ a)) (segIndex p)) (e.left ≫ z) := by
  refine Iff.trans ?_ ((JSigma ρ σ (𝒩.N ⊗ X)).valueAt_extend_le (B := segments ρ X 𝒩)
    (X := constantFamily X 𝒩 K) (a ≫ (stageTerms X 𝒩 K.A).arrow) I (constAt W z) |>.trans ?_)
  · rw [extensionValue, stageHomIso_app]
    refine Iff.trans ?_ (constants_relates (D := K.A) _ _).symm
    rw [valOf_constAt]
  · refine forall₄_congr fun V e p _ => (constants_relates (D := K.A) _ _).trans ?_
    have hz : valOf (e ≫ constAt W z) = e.left ≫ z :=
      (comp_valOf e (constAt W z)).trans (congrArg (e.left ≫ ·) (valOf_constAt z))
    have ht : stageValue (e ≫ a ≫ (stageTerms X 𝒩 K.A).arrow) p =
        entry (stagePrefix (e ≫ a)) (segIndex p) :=
      (congrArg (stageValue · p) (Category.assoc _ _ _).symm).trans (stageTerms_app (e ≫ a) p)
    exact iff_of_eq (congrArg₂ K.A.relates ht hz)

/-- At a principal ideal the extension has the entry as its value. -/
theorem extensionValue_unit (a : W ⟶ family (historyDiagram X 𝒩 K.A))
    (p : W ⟶ (segments ρ X 𝒩).carrier) :
    extensionValue a (p ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).unit (segments ρ X 𝒩)).arrow) =
      entry (stagePrefix a) (segIndex p) := by
  have key : ∀ z : W.left ⟶ K.A.carrier, K.A.relates (extensionValue a
      (p ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).unit (segments ρ X 𝒩)).arrow)) z ↔
        K.A.relates (entry (stagePrefix a) (segIndex p)) z := by
    intro z
    rw [extensionValue_le]
    constructor
    · intro h
      have k := h (𝟙 W) p (by
        rw [Category.id_comp, IdealSubmonad.mem_unit]
        exact OmegaCat.refl _ _)
      rw [Category.id_comp] at k
      exact (congrArg (K.A.relates _) (Category.id_comp z)).mp k
    · intro h V e q hq
      rw [← Category.assoc, IdealSubmonad.mem_unit, segments_relates] at hq
      have k := K.A.reindex e.left h
      rw [comp_entry, comp_prefixOf, comp_segIndex] at k
      exact K.A.trans (entry_mono _ hq) k
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

/-- Substitution at the stage `n` over `x`. -/
abbrev atStage (n : T ⟶ 𝒩.N) (x : T ⟶ X) (e : S ⟶ T) :
    Over.mk (e ≫ lift n x) ⟶ Over.mk (lift n x) := Over.homMk e rfl

/-- `J₁` is the image of the ideal `I` of `T_m` under the inclusion `T_m ⊆ T_n`. -/
def IsInclusionImage {m n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (I : Over.mk (lift m x) ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier)
    (J₁ : Over.mk (lift n x) ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (q : Over.mk (e ≫ lift n x) ⟶ (segments ρ X 𝒩).carrier),
    (JSigma ρ σ (𝒩.N ⊗ X)).Mem (segments ρ X 𝒩) q (atStage n x e ≫ J₁) ↔
      Locally S fun _ d => ∃ p : Over.mk ((d ≫ e) ≫ lift m x) ⟶ (segments ρ X 𝒩).carrier,
        (JSigma ρ σ (𝒩.N ⊗ X)).Mem (segments ρ X 𝒩) p (atStage m x (d ≫ e) ≫ I) ∧
          𝒩.le.Factors (lift (d ≫ segIndex q) (segIndex p))

/-- **Restriction is precomposition with `J(T_m ⊆ T_n)`**: `(a|_m)^#(I) = a^#(J(ι)(I))`. -/
theorem extensionValue_restrict {m n : T ⟶ 𝒩.N} {x : T ⟶ X}
    {a : Over.mk (lift n x) ⟶ family (historyDiagram X 𝒩 K.A)}
    {b : Over.mk (lift m x) ⟶ family (historyDiagram X 𝒩 K.A)}
    (hab : (historyDiagram X 𝒩 K.A).Res a.left m b.left)
    {I : Over.mk (lift m x) ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier}
    {J₁ : Over.mk (lift n x) ⟶ ((JSigma ρ σ (𝒩.N ⊗ X)).obj (segments ρ X 𝒩)).carrier}
    (hJ : IsInclusionImage I J₁) : extensionValue b I = extensionValue a J₁ := by
  have ht := ((history_res _ _ _).mp hab).1
  have hmn : 𝒩.le.Factors (lift m n) := by
    have k := hab.le
    rw [family_stage a] at k
    change 𝒩.le.Factors (lift m (lift n x ≫ fst _ _)) at k
    rwa [lift_fst] at k
  -- the entries of the restriction are entries of the prefix
  have he : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ m)) →
      entry (e ≫ prefixOf b.left) i = entry (e ≫ prefixOf a.left) i := fun e i hi =>
    ht.entry e i hi
  have key : ∀ z : T ⟶ K.A.carrier, K.A.relates (extensionValue b I) z ↔
      K.A.relates (extensionValue a J₁) z := by
    intro z
    rw [extensionValue_le, extensionValue_le]
    constructor
    · intro h V e q hq
      have hV : V.hom = e.left ≫ lift n x := (Over.w e).symm
      let j : Over.mk (e.left ≫ lift n x) ⟶ V := Over.homMk (𝟙 _) (by
        rw [Category.id_comp]
        exact hV)
      have hq' := (hJ e.left (j ≫ q)).mp (by
        have k := (JSigma ρ σ (𝒩.N ⊗ X)).mem_reindex hq j
        have e₁ : j ≫ e = atStage n x e.left := Over.OverMorphism.ext (Category.id_comp _)
        rwa [← Category.assoc, e₁] at k)
      obtain ⟨U, d, hd, p, hp, hle⟩ := hq'
      refine K.A.reflect d ?_
      have k := h (atStage m x (d ≫ e.left)) p hp
      have hi : 𝒩.le.Factors (lift (segIndex p) ((d ≫ e.left) ≫ m)) := by
        have k := segIndex_le p
        change 𝒩.le.Factors (lift _ (((d ≫ e.left) ≫ lift m x) ≫ fst _ _)) at k
        rwa [Category.assoc _ (lift m x), lift_fst] at k
      have e₁ : stagePrefix (atStage m x (d ≫ e.left) ≫ b) =
            (d ≫ e.left) ≫ prefixOf b.left := (comp_prefixOf _ _).symm
      rw [e₁, he _ _ hi] at k
      have e₂ : stagePrefix (e ≫ a) = e.left ≫ prefixOf a.left := (comp_prefixOf _ _).symm
      rw [e₂, comp_entry, ← Category.assoc]
      have e₃ : (segIndex (W := Over.mk (e.left ≫ lift n x)) (j ≫ q) : V.left ⟶ 𝒩.N) =
          segIndex q := (comp_segIndex j q).symm.trans (Category.id_comp _)
      rw [e₃] at hle
      refine K.A.trans (entry_mono _ hle) ?_
      have k' : K.A.relates _ ((d ≫ e.left) ≫ z) := k
      rwa [Category.assoc d e.left z] at k'
    · intro h V e p hp
      have hV : V.hom = e.left ≫ lift m x := (Over.w e).symm
      have hi : 𝒩.le.Factors (lift (segIndex p) (e.left ≫ m)) := by
        have k := segIndex_le p
        rwa [hV, Category.assoc, lift_fst] at k
      let V' : Over (𝒩.N ⊗ X) := Over.mk (e.left ≫ lift n x)
      have hi' : 𝒩.le.Factors (lift (segIndex p) (V'.hom ≫ fst _ _)) := by
        change 𝒩.le.Factors (lift (segIndex p) ((e.left ≫ lift n x) ≫ fst _ _))
        rw [Category.assoc, lift_fst]
        exact 𝒩.le_trans hi (𝒩.le_precomp hmn e.left)
      let j : Over.mk ((𝟙 _ ≫ e.left) ≫ lift m x) ⟶ V := Over.homMk (𝟙 _) (by
        rw [hV]
        exact (Category.assoc _ _ _).symm)
      have hq := (hJ e.left (segAt ρ (W := V') (segIndex (W := V) p) hi')).mpr (Locally.here
        ⟨j ≫ p, by
          have k := (JSigma ρ σ (𝒩.N ⊗ X)).mem_reindex hp j
          have e₁ : j ≫ e = atStage m x (𝟙 _ ≫ e.left) := Over.OverMorphism.ext rfl
          rwa [← Category.assoc, e₁] at k, by
          rw [segIndex_segAt, Category.id_comp, ← comp_segIndex]
          exact (congrArg (fun t => 𝒩.le.Factors (lift (segIndex p) t))
            (Category.id_comp (segIndex p))).mpr (𝒩.le_refl _)⟩)
      have k := h (atStage n x e.left) _ hq
      rw [segIndex_segAt] at k
      have e₁ : stagePrefix (e ≫ b) = e.left ≫ prefixOf b.left := (comp_prefixOf _ _).symm
      have e₂ : stagePrefix (atStage n x e.left ≫ a) =
        e.left ≫ prefixOf a.left := (comp_prefixOf _ _).symm
      rw [e₁, he _ _ hi]
      rwa [e₂] at k
  exact (Admitted.submonad ρ σ).algebra_separated K ((key _).mpr (K.A.refl _))
    ((key _).mp (K.A.refl _))

end Algebras

end InverseDiagram

end EffectiveDomainTheory
