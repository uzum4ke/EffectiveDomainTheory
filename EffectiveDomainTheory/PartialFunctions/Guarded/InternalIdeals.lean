import EffectiveDomainTheory.PartialFunctions.Guarded.InverseConstants
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedMonad

/-!
# Admission in the topos of trees (Definition 34.21)

The ideals of a diagram of posets `P` in the topos of trees are described by their stages.

* **Lower closure, inhabitedness and directedness are checked stagewise**
  (`InverseDiagram.isIdeal_iff`, `InverseDiagram.isIdeal_iff_fibres`), since finite limits and
  images are componentwise.
* **Through a stage `n` an ideal consists of ordinary ideals** `Iᵢ` of `Pᵢ` whose members restrict
  to members, `Idl(rⱼᵢ)(Iᵢ) ⊆ Iⱼ` (`InverseDiagram.idealsEquiv`).
* **Upper tests into `ΔΣ`** on the prefix have the components `u r₀ᵢ` for a unique semidecidable
  upper predicate `u` of `P₀` (`InverseDiagram.testsEquiv`).
* **`J^int`** is admission with `ΔΣ` (`InverseDiagram.internalSubmonad`). An ideal is admitted
  exactly when `I₀ ∈ J(P₀)` and `χ_{Iᵢ}(u r₀ᵢ) = χ_{I₀}(u)` (`InverseDiagram.admitted_iff`).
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
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Existential statements at elements -/

section Elements

variable {A B D : InverseDiagram 𝒩 X}

theorem at_existsOn (R : Subobject (A ⊗ B)) (b : T ⟶ B.total) :
    At (existsOn A R) b ↔
      Locally T (fun S e => ∃ a : S ⟶ A.total, Related R a (e ≫ b)) := by
  refine (at_exists (snd A B) R b).trans ⟨fun h => h.map ?_, fun h => h.map ?_⟩
  · rintro S e ⟨w, hw, hR⟩
    refine ⟨w ≫ (fst A B).arrow, ?_⟩
    rw [← hw]
    exact (related_iff_at w).mpr hR
  · rintro S e ⟨a, ha⟩
    exact ⟨pair a (e ≫ b) ha.stage ha.base, pair_snd _ _ _ _,
      (related_iff_pair ha.stage ha.base).mp ha⟩

/-- **A cover of diagrams with witnesses is a cover of every element with witnesses.** -/
theorem locally_elements (R : Subobject (A ⊗ B)) :
    Locally B (fun D e => ∃ a : D ⟶ A, R.Factors (lift a e)) ↔
      ∀ ⦃T : C⦄ (b : T ⟶ B.total),
        Locally T (fun S e => ∃ a : S ⟶ A.total, Related R a (e ≫ b)) := by
  have h := holds_existsOn R (𝟙 B)
  simp only [Category.comp_id] at h
  rw [← h, factors_iff_at]
  constructor
  · intro k T b
    refine (at_existsOn R b).mp ?_
    have k' := holds_precomp k b
    rwa [id_arrow, Category.comp_id] at k'
  · intro k
    exact (at_existsOn R _).mpr (k _)

/-- **Over a free diagram it is enough to have witnesses for the generating element.** -/
theorem locally_free {W : Over (𝒩.N ⊗ X)} (R : Subobject (A ⊗ free W)) :
    Locally (free W) (fun D e => ∃ a : D ⟶ A, R.Factors (lift a e)) ↔
      Locally W.left (fun S e => ∃ a : S ⟶ A.total, Related R a (e ≫ freeUnit W)) := by
  refine ⟨fun h => (locally_elements R).mp h (freeUnit W), fun h => ?_⟩
  refine (locally_elements R).mpr fun T w => ?_
  let v : T ⟶ W.left := w ≫ (𝒩.below (overStage W)).arrow ≫ fst _ _
  have hw : (free W).Res (v ≫ freeUnit W) (w ≫ (free W).stage) w := free_res_unit W w
  obtain ⟨S, e, he, a, ha⟩ := h
  refine ⟨pullback e v, pullback.snd e v, inferInstance, ?_⟩
  let p := pullback.fst e v
  let q := pullback.snd e v
  have hpq : p ≫ e = q ≫ v := pullback.condition
  have ha' : Related R (p ≫ a) (q ≫ v ≫ freeUnit W) := by
    have k := ha.comp p
    rwa [← Category.assoc p e, hpq, Category.assoc] at k
  have hr := hw.comp q
  obtain ⟨b, hb⟩ := exists_res (A := A) (a := p ≫ a) (m := q ≫ w ≫ (free W).stage) (by
    rw [ha'.stage]
    exact hr.le)
  exact ⟨b, ha'.res hb hr⟩

theorem related_inf (F G : Subobject (A ⊗ B)) (a : T ⟶ A.total) (b : T ⟶ B.total) :
    Related (F ⊓ G) a b ↔ Related F a b ∧ Related G a b := by
  constructor
  · intro h
    exact ⟨h.mono inf_le_left, h.mono inf_le_right⟩
  · rintro ⟨h, h'⟩
    have hs := h.stage
    have hb := h.base
    rw [related_iff_pair hs hb] at h h' ⊢
    exact (at_inf _ _ _).mpr ⟨h, h'⟩

/-- The subobject of the pairs whose images under `f` and `g` are related. -/
abbrev relPull (F : Subobject (A ⊗ B)) {A' B' : InverseDiagram 𝒩 X} (f : A' ⟶ A) (g : B' ⟶ B) :
    Subobject (A' ⊗ B') :=
  (Subobject.pullback (lift (fst A' B' ≫ f) (snd A' B' ≫ g))).obj F

theorem factors_relPull (F : Subobject (A ⊗ B)) {A' B' : InverseDiagram 𝒩 X} (f : A' ⟶ A)
    (g : B' ⟶ B) (a : D ⟶ A') (b : D ⟶ B') :
    (relPull F f g).Factors (lift a b) ↔ F.Factors (lift (a ≫ f) (b ≫ g)) := by
  refine (holds_pull _ _ _).trans ?_
  rw [comp_lift, lift_fst_assoc, lift_snd_assoc]

end Elements

/-! ## Relations between families -/

section Relations

variable [∀ S : C, MonoidalClosed (Over S)] {A B : InverseDiagram 𝒩 X}

/-- A relation of families, on the elements of the product. -/
def relLocus (F : Subobject (family A ⊗ family B)) : Subobject (A ⊗ B).total :=
  let w : (A ⊗ B).total ⟶ 𝒩.N ⊗ X := lift (A ⊗ B).stage (A ⊗ B).base
  let a := asFamily (A := A) (fst A B).arrow w (by rw [comp_lift, Hom.stage, Hom.base])
  let b := asFamily (A := B) (snd A B).arrow w (by rw [comp_lift, Hom.stage, Hom.base])
  pull (lift a b).left (lower F)

theorem factors_relLocus (F : Subobject (family A ⊗ family B)) {W : Over (𝒩.N ⊗ X)}
    (a : W ⟶ family A) (b : W ⟶ family B) (w : W.left ⟶ (A ⊗ B).total)
    (h₁ : w ≫ (fst A B).arrow = a.left) (h₂ : w ≫ (snd A B).arrow = b.left) :
    (relLocus F).Factors w ↔ F.Factors (lift a b) := by
  have hw : w ≫ lift (A ⊗ B).stage (A ⊗ B).base = W.hom := by
    rw [comp_lift, ← fst_stage, ← fst_base, h₁, ← comp_lift]
    exact Over.w a
  let w' : W ⟶ Over.mk (lift (A ⊗ B).stage (A ⊗ B).base) := Over.homMk w hw
  rw [relLocus, holds_pull]
  change (lower F).Factors (w'.left ≫ _) ↔ _
  rw [← Over.comp_left, factors_lower, comp_lift]
  have e₁ : w' ≫ asFamily (A := A) (fst A B).arrow (lift (A ⊗ B).stage (A ⊗ B).base)
      (by rw [comp_lift, Hom.stage, Hom.base]) = a := Over.OverMorphism.ext h₁
  have e₂ : w' ≫ asFamily (A := B) (snd A B).arrow (lift (A ⊗ B).stage (A ⊗ B).base)
      (by rw [comp_lift, Hom.stage, Hom.base]) = b := Over.OverMorphism.ext h₂
  rw [e₁, e₂]

/-- A relation of families is closed under restriction in both arguments. -/
def ClosedRel (F : Subobject (family A ⊗ family B)) : Prop :=
  ∀ ⦃W W' : Over (𝒩.N ⊗ X)⦄ (c : W'.left ⟶ W.left) ⦃a : W ⟶ family A⦄ ⦃b : W ⟶ family B⦄
    ⦃a' : W' ⟶ family A⦄ ⦃b' : W' ⟶ family B⦄,
    A.Res (c ≫ a.left) (W'.hom ≫ fst _ _) a'.left → B.Res (c ≫ b.left) (W'.hom ≫ fst _ _) b'.left →
      F.Factors (lift a b) → F.Factors (lift a' b')

theorem isClosed_relLocus {F : Subobject (family A ⊗ family B)} (hF : ClosedRel F) :
    IsClosed (A ⊗ B) (relLocus F) := by
  intro T w w' m hr hw
  let d : T ⟶ 𝒩.N ⊗ X := w ≫ lift (A ⊗ B).stage (A ⊗ B).base
  let d' : T ⟶ 𝒩.N ⊗ X := w' ≫ lift (A ⊗ B).stage (A ⊗ B).base
  have k : ∀ (w : T ⟶ (A ⊗ B).total), (w ≫ (fst A B).arrow) ≫ lift A.stage A.base =
      w ≫ lift (A ⊗ B).stage (A ⊗ B).base ∧ (w ≫ (snd A B).arrow) ≫ lift B.stage B.base =
        w ≫ lift (A ⊗ B).stage (A ⊗ B).base := fun w => by
    constructor
    · rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
    · rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
  let a := asFamily (A := A) (w ≫ (fst A B).arrow) d (k w).1
  let b := asFamily (A := B) (w ≫ (snd A B).arrow) d (k w).2
  let a' := asFamily (A := A) (w' ≫ (fst A B).arrow) d' (k w').1
  let b' := asFamily (A := B) (w' ≫ (snd A B).arrow) d' (k w').2
  have h := (factors_relLocus F a b w rfl rfl).mp hw
  have e : d' ≫ fst _ _ = m := by rw [Category.assoc, lift_fst, hr.stage]
  refine (factors_relLocus F a' b' w' rfl rfl).mpr (hF (𝟙 T) ?_ ?_ h)
  · change A.Res (𝟙 T ≫ w ≫ (fst A B).arrow) (d' ≫ fst _ _) (w' ≫ (fst A B).arrow)
    rw [Category.id_comp, e]
    exact (fst A B).natural hr
  · change B.Res (𝟙 T ≫ w ≫ (snd A B).arrow) (d' ≫ fst _ _) (w' ≫ (snd A B).arrow)
    rw [Category.id_comp, e]
    exact (snd A B).natural hr

/-- A relation of diagrams from a relation of families which is closed under restriction. -/
def ofFam {F : Subobject (family A ⊗ family B)} (hF : ClosedRel F) : Subobject (A ⊗ B) :=
  ofStages _ (isClosed_relLocus hF)

theorem related_ofFam {F : Subobject (family A ⊗ family B)} (hF : ClosedRel F)
    {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family A) (b : W ⟶ family B) :
    Related (ofFam hF) a.left b.left ↔ F.Factors (lift a b) := by
  have hs : a.left ≫ A.stage = b.left ≫ B.stage := by rw [family_stage, family_stage]
  have hb : a.left ≫ A.base = b.left ≫ B.base := by rw [family_base, family_base]
  rw [related_iff_pair hs hb, ofFam, at_ofStages,
    factors_relLocus F a b _ (pair_fst _ _ _ _) (pair_snd _ _ _ _)]

theorem closedRel_stageFam (F : Subobject (A ⊗ B)) : ClosedRel (stageFam F) := by
  intro W W' c a b a' b' ha hb h
  rw [factors_stageFam] at h ⊢
  exact (h.comp c).res ha hb

/-- Elements over a common stage and base point are families. -/
theorem related_ext {F G : Subobject (A ⊗ B)}
    (h : ∀ ⦃W : Over (𝒩.N ⊗ X)⦄ (a : W ⟶ family A) (b : W ⟶ family B),
      Related F a.left b.left ↔ Related G a.left b.left) : F = G := by
  refine ext_at fun T w => ?_
  let d : T ⟶ 𝒩.N ⊗ X := w ≫ lift (A ⊗ B).stage (A ⊗ B).base
  let a := asFamily (A := A) (w ≫ (fst A B).arrow) d (by
    rw [Category.assoc, comp_lift, Hom.stage, Hom.base])
  let b := asFamily (A := B) (w ≫ (snd A B).arrow) d (by
    rw [Category.assoc, comp_lift, Hom.stage, Hom.base])
  rw [← related_iff_at, ← related_iff_at]
  exact h a b

end Relations

/-! ## Ideals are checked stagewise -/

/-- A family of ideals is determined by its relation of membership. -/
theorem ideal_family_injective {C : Type u} [Category.{v} C] [Regular C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
    {P : OmegaCat ρ} {Γ : C} {I K : Γ ⟶ (Ideal.obj P).carrier}
    (h : Family.changeParam (Ideal.family P) I = Family.changeParam (Ideal.family P) K) : I = K :=
  Ideal.ext P fun D e a => by
    rw [Ideal.Mem, Ideal.Mem, ← Family.holds_changeParam, ← Family.holds_changeParam, h]

/-- The relation of membership of an encoded family of ideals is the given one. -/
theorem changeParam_encode {C : Type u} [Category.{v} C] [Regular C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
    {P : OmegaCat ρ} {Γ : C} (F : Subobject (P.carrier ⊗ Γ)) (h : Ideal.IsIdeal P F) :
    Family.changeParam (Ideal.family P) (Ideal.encode P F h) = F :=
  Family.restrict_encode _ _ _

section Ideals

variable [∀ S : C, MonoidalClosed (Over S)]
variable (P : OmegaCat (truthRepresentation X 𝒩 ρ)) {Γ Δ : InverseDiagram 𝒩 X}

/-- **The stagewise conditions on a family of ideals**: lower closure, inhabitedness and
directedness of `F(-, γ) ⊆ Pₙ` for the elements `γ` of `Γ` at each stage `n`. -/
structure IsStageIdeal (F : Subobject (P.carrier ⊗ Γ)) : Prop where
  lower ⦃T : C⦄ {a b : T ⟶ P.carrier.total} {γ : T ⟶ Γ.total} :
    Below P a b → Related F b γ → Related F a γ
  inhabited ⦃T : C⦄ (γ : T ⟶ Γ.total) :
    Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, Related F a (e ≫ γ))
  directed ⦃T : C⦄ {a b : T ⟶ P.carrier.total} {γ : T ⟶ Γ.total} :
    Related F a γ → Related F b γ → Locally T (fun S e => ∃ c : S ⟶ P.carrier.total,
      Related F c (e ≫ γ) ∧ Below P (e ≫ a) c ∧ Below P (e ≫ b) c)

/-- The upper bounds in `F(-, γ)` of two generalized elements. -/
def boundRel (F : Subobject (P.carrier ⊗ Γ)) {D : InverseDiagram 𝒩 X} (a b : D ⟶ P.carrier)
    (j : D ⟶ Γ) : Subobject (P.carrier ⊗ D) :=
  relPull F (𝟙 _) j ⊓ ((Subobject.pullback (lift (snd _ _ ≫ a) (fst _ _))).obj P.matrix ⊓
    (Subobject.pullback (lift (snd _ _ ≫ b) (fst _ _))).obj P.matrix)

variable {P}

theorem factors_boundRel (F : Subobject (P.carrier ⊗ Γ)) {D E : InverseDiagram 𝒩 X}
    (a b : D ⟶ P.carrier) (j : D ⟶ Γ) (z : E ⟶ P.carrier) (e : E ⟶ D) :
    (boundRel P F a b j).Factors (lift z e) ↔ Family.Holds F z (e ≫ j) ∧
      P.relates (e ≫ a) z ∧ P.relates (e ≫ b) z := by
  rw [boundRel, holds_inf, holds_inf, factors_relPull, Category.comp_id]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine (holds_pull _ _ _).trans ?_
    rw [comp_lift, lift_snd_assoc, lift_fst]
  · refine (holds_pull _ _ _).trans ?_
    rw [comp_lift, lift_snd_assoc, lift_fst]

theorem related_boundRel (F : Subobject (P.carrier ⊗ Γ)) {D : InverseDiagram 𝒩 X}
    (a b : D ⟶ P.carrier) (j : D ⟶ Γ) (z : T ⟶ P.carrier.total) (d : T ⟶ D.total) :
    Related (boundRel P F a b j) z d ↔ Related F z (d ≫ j.arrow) ∧
      Below P (d ≫ a.arrow) z ∧ Below P (d ≫ b.arrow) z := by
  have key : ∀ (hs : z ≫ P.carrier.stage = d ≫ D.stage) (hb : z ≫ P.carrier.base = d ≫ D.base),
      Related (boundRel P F a b j) z d ↔ Related F z (d ≫ j.arrow) ∧
        Below P (d ≫ a.arrow) z ∧ Below P (d ≫ b.arrow) z := by
    intro hs hb
    let W : Over (𝒩.N ⊗ X) := Over.mk (z ≫ lift P.carrier.stage P.carrier.base)
    let z' : W ⟶ family P.carrier := asFamily (A := P.carrier) z _ rfl
    let d' : W ⟶ family D := asFamily (A := D) d _ (family_eq hs hb)
    have k := related_extension (boundRel P F a b j) z' d'
    refine k.symm.trans ((factors_boundRel F a b j _ _).trans ?_)
    have e : ∀ {E : InverseDiagram 𝒩 X} (f : D ⟶ E),
        extension d' ≫ f = extension (d' ≫ familyMap f) := fun f => by
      apply (freeEquiv W _).injective
      refine Over.OverMorphism.ext ?_
      change freeUnit W ≫ (extension d' ≫ f).arrow =
        freeUnit W ≫ (extension (d' ≫ familyMap f)).arrow
      rw [comp_arrow, ← Category.assoc, extension_unit, extension_unit]
      rfl
    rw [e, e, e]
    exact and_congr (related_extension F z' _)
      (and_congr (related_extension P.matrix _ z') (related_extension P.matrix _ z'))
  constructor
  · exact fun h => (key h.stage h.base).mp h
  · rintro ⟨h, h'⟩
    exact (key (h.stage.trans (stage_comp j d)) (h.base.trans (base_comp j d))).mpr ⟨h, h'⟩

/-- **Lower closure, inhabitedness and directedness are checked stagewise.** -/
theorem isIdeal_iff (F : Subobject (P.carrier ⊗ Γ)) : Ideal.IsIdeal P F ↔ IsStageIdeal P F := by
  constructor
  · intro h
    refine ⟨fun T a b γ hab hb => ?_, fun T γ => ?_, fun T a b γ ha hb => ?_⟩
    · let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
      let a' := asFamily (A := P.carrier) a w rfl
      let b' := asFamily (A := P.carrier) b w (family_eq hab.stage hab.base)
      let γ' := asFamily (A := Γ) γ w (family_eq (hab.stage.trans hb.stage)
        (hab.base.trans hb.base))
      exact (related_extension F a' γ').mp (h.lower (extension γ')
        ((related_extension P.matrix a' b').mpr hab) ((related_extension F b' γ').mpr hb))
    · have k := h.inhabited (𝟙 Γ)
      simp only [Category.comp_id] at k
      exact (locally_elements F).mp k γ
    · let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
      let a' := asFamily (A := P.carrier) a w rfl
      let b' := asFamily (A := P.carrier) b w
        (family_eq (ha.stage.trans hb.stage.symm) (ha.base.trans hb.base.symm))
      let γ' := asFamily (A := Γ) γ w (family_eq ha.stage ha.base)
      have k := h.directed (extension γ') ((related_extension F a' γ').mpr ha)
        ((related_extension F b' γ').mpr hb)
      have k' := locally_free (W := Over.mk w)
        (boundRel P F (extension a') (extension b') (extension γ'))
        |>.mp (k.map fun D e ⟨z, hz⟩ => ⟨z, (factors_boundRel F _ _ _ z e).mpr hz⟩)
      refine k'.map fun S e ⟨z, hz⟩ => ⟨z, ?_⟩
      have hz' := (related_boundRel F _ _ _ z (e ≫ freeUnit (Over.mk w))).mp hz
      simp only [Category.assoc, extension_unit] at hz'
      exact hz'
  · intro h
    refine ⟨fun j a b hab hb => ?_, fun j => ?_, fun {D} j a b ha hb => ?_⟩
    · exact (factors_lift_iff _ _).mpr (h.lower ((below_iff a b).mp hab)
        ((factors_lift_iff b j).mp hb))
    · have k := (locally_elements (relPull F (𝟙 _) j)).mpr fun T b => by
        refine (h.inhabited (b ≫ j.arrow)).map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩
        rw [related_pull, id_arrow, Category.comp_id, Category.assoc]
        exact ha
      refine k.map fun D e ⟨a, ha⟩ => ⟨a, ?_⟩
      rwa [factors_relPull, Category.comp_id] at ha
    · have k := (locally_elements (boundRel P F a b j)).mpr fun T d => by
        have ha' := ((factors_lift_iff a j).mp ha).comp d
        have hb' := ((factors_lift_iff b j).mp hb).comp d
        refine (h.directed ha' hb').map fun S e ⟨z, hz⟩ => ⟨z, ?_⟩
        rw [related_boundRel]
        simpa only [Category.assoc] using hz
      exact k.map fun E e ⟨z, hz⟩ => ⟨z, (factors_boundRel F a b j z e).mp hz⟩

/-- An element over the stage and base point of a family is a family. -/
theorem exists_family {A B : InverseDiagram 𝒩 X} {W : Over (𝒩.N ⊗ X)} (a : W.left ⟶ A.total)
    (b : W ⟶ family B) (hs : a ≫ A.stage = b.left ≫ B.stage) (hb : a ≫ A.base = b.left ≫ B.base) :
    ∃ a' : W ⟶ family A, a'.left = a :=
  ⟨Over.homMk a ((family_eq hs hb).symm.trans (Over.w b)), rfl⟩

/-- **The ideals of a diagram are families of ordinary ideals of its stages**: the conditions are
those on ideals of the family of posets, over `N × X`. -/
theorem isIdeal_iff_fibres (F : Subobject (P.carrier ⊗ Γ)) :
    Ideal.IsIdeal P F ↔ Ideal.IsIdeal (fibres P) (stageFam F) := by
  rw [isIdeal_iff]
  constructor
  · intro h
    refine ⟨fun j a b hab hb => ?_, fun {W} j => ?_, fun {W} j a b ha hb => ?_⟩
    · exact (factors_stageFam F a j).mpr (h.lower ((fibres_relates P a b).mp hab)
        ((factors_stageFam F b j).mp hb))
    · refine (Slice.locally_left.mpr (h.inhabited j.left)).map fun V e ⟨a, ha⟩ => ?_
      obtain ⟨a', rfl⟩ := exists_family (A := P.carrier) a (e ≫ j) ha.stage ha.base
      exact ⟨a', (factors_stageFam F a' (e ≫ j)).mpr ha⟩
    · refine (Slice.locally_left.mpr (h.directed ((factors_stageFam F a j).mp ha)
        ((factors_stageFam F b j).mp hb))).map fun V e ⟨c, hc, h₁, h₂⟩ => ?_
      obtain ⟨c', rfl⟩ := exists_family (A := P.carrier) c (e ≫ j) hc.stage hc.base
      exact ⟨c', (factors_stageFam F c' (e ≫ j)).mpr hc, (fibres_relates P (e ≫ a) c').mpr h₁,
        (fibres_relates P (e ≫ b) c').mpr h₂⟩
  · intro h
    refine ⟨fun T a b γ hab hb => ?_, fun T γ => ?_, fun T a b γ ha hb => ?_⟩
    · let γ' := asFamily (A := Γ) γ _ rfl
      obtain ⟨b', hb'⟩ := exists_family (A := P.carrier) b γ' hb.stage hb.base
      obtain ⟨a', ha'⟩ := exists_family (A := P.carrier) a γ' (hab.stage.trans hb.stage)
        (hab.base.trans hb.base)
      have k := h.lower γ' (a := a') (b := b') ((fibres_relates P a' b').mpr (by
        rw [ha', hb']; exact hab)) ((factors_stageFam F b' γ').mpr (by rw [hb']; exact hb))
      have k' := (factors_stageFam F a' γ').mp k
      rwa [ha'] at k'
    · let γ' := asFamily (A := Γ) γ _ rfl
      refine Slice.locally_left.mp ((h.inhabited γ').map fun V e ⟨a, ha⟩ => ?_)
      exact ⟨a.left, (factors_stageFam F a (e ≫ γ')).mp ha⟩
    · let γ' := asFamily (A := Γ) γ _ rfl
      obtain ⟨a', ha'⟩ := exists_family (A := P.carrier) a γ' ha.stage ha.base
      obtain ⟨b', hb'⟩ := exists_family (A := P.carrier) b γ' hb.stage hb.base
      refine Slice.locally_left.mp ((h.directed γ' (a := a') (b := b')
        ((factors_stageFam F a' γ').mpr (by rw [ha']; exact ha))
        ((factors_stageFam F b' γ').mpr (by rw [hb']; exact hb))).map
          fun V e ⟨c, hc, h₁, h₂⟩ => ?_)
      refine ⟨c.left, (factors_stageFam F c (e ≫ γ')).mp hc, ?_, ?_⟩
      · have k := (fibres_relates P (e ≫ a') c).mp h₁
        rwa [Over.comp_left, ha'] at k
      · have k := (fibres_relates P (e ≫ b') c).mp h₂
        rwa [Over.comp_left, hb'] at k

/-! ### Ideals through a stage -/

variable [MonoidalClosed (InverseDiagram 𝒩 X)]

/-- `a ∈ I(γ)`, for an ideal `I` over `Γ` and elements `a`, `γ` at the same stage. -/
abbrev MemAt (I : Γ ⟶ (Ideal.obj P).carrier) (a : T ⟶ P.carrier.total) (γ : T ⟶ Γ.total) : Prop :=
  Related (Family.changeParam (Ideal.family P) I) a γ

theorem mem_iff_memAt {D : InverseDiagram 𝒩 X} (I : Γ ⟶ (Ideal.obj P).carrier) (a : D ⟶ P.carrier)
    (e : D ⟶ Γ) : Ideal.Mem P a (e ≫ I) ↔ MemAt I a.arrow e.arrow := by
  exact (Family.holds_changeParam _ _ _ _).symm.trans (factors_lift_iff a e)

theorem memAt_comp (e : Δ ⟶ Γ) (I : Γ ⟶ (Ideal.obj P).carrier) (a : T ⟶ P.carrier.total)
    (d : T ⟶ Δ.total) : MemAt (e ≫ I) a d ↔ MemAt I a (d ≫ e.arrow) := by
  have h : Family.changeParam (Ideal.family P) (e ≫ I) =
      relPull (Family.changeParam (Ideal.family P) I) (𝟙 _) e := by
    refine eq_of_holds fun D w => ?_
    have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hw, factors_relPull, Category.comp_id]
    refine (Family.holds_changeParam _ _ _ _).trans (Iff.trans ?_
      (Family.holds_changeParam _ _ _ _).symm)
    simp only [Category.assoc]
  rw [MemAt, h, related_pull, id_arrow, Category.comp_id]

theorem memAt_isStageIdeal (I : Γ ⟶ (Ideal.obj P).carrier) :
    IsStageIdeal P (Family.changeParam (Ideal.family P) I) :=
  (isIdeal_iff _).mp (Ideal.isIdeal P I)

/-- An ideal is determined by its members at every stage. -/
theorem ideal_hom_ext {I K : Γ ⟶ (Ideal.obj P).carrier}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ P.carrier.total) (γ : T ⟶ Γ.total), MemAt I a γ ↔ MemAt K a γ) :
    I = K :=
  Ideal.ext P fun D e a => by rw [mem_iff_memAt, mem_iff_memAt, h]

/-- The ordinary ideals of the stages of an ideal. -/
def stageIdeals (I : Γ ⟶ (Ideal.obj P).carrier) : family Γ ⟶ (Ideal.obj (fibres P)).carrier :=
  Ideal.encode (fibres P) (stageFam (Family.changeParam (Ideal.family P) I))
    ((isIdeal_iff_fibres _).mp (Ideal.isIdeal P I))

theorem changeParam_stageIdeals (I : Γ ⟶ (Ideal.obj P).carrier) :
    Family.changeParam (Ideal.family (fibres P)) (stageIdeals I) =
      stageFam (Family.changeParam (Ideal.family P) I) := changeParam_encode _ _

theorem mem_stageIdeals (I : Γ ⟶ (Ideal.obj P).carrier) {W : Over (𝒩.N ⊗ X)}
    (a : W ⟶ family P.carrier) (γ : W ⟶ family Γ) :
    Ideal.Mem (fibres P) a (γ ≫ stageIdeals I) ↔ MemAt I a.left γ.left := by
  rw [stageIdeals, Ideal.mem_encode]
  exact factors_stageFam _ a γ

/-- `Idl(rⱼᵢ)(Iᵢ) ⊆ Iⱼ`: the members of a family of ideals restrict to members. -/
def RestrictsIdeals (K : family Γ ⟶ (Ideal.obj (fibres P)).carrier) : Prop :=
  ClosedRel (Family.changeParam (Ideal.family (fibres P)) K)

theorem isIdeal_ofFam (K : family Γ ⟶ (Ideal.obj (fibres P)).carrier) (hK : RestrictsIdeals K) :
    Ideal.IsIdeal (fibres P) (stageFam (ofFam hK)) := by
  have e : stageFam (ofFam hK) = Family.changeParam (Ideal.family (fibres P)) K :=
    eq_of_holds fun W w => by
      have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      rw [hw, factors_stageFam, related_ofFam]
      exact Iff.rfl
  rw [e]
  exact Ideal.isIdeal (fibres P) K

variable (P Γ) in
/-- **An ideal of a diagram over `Γ` is a family of ordinary ideals `Iᵢ` of the stages with
`Idl(rⱼᵢ)(Iᵢ) ⊆ Iⱼ`.** For `Γ` free on an element at the stage `n` these are the ideals through
the stage `n`. -/
def idealsEquiv : (Γ ⟶ (Ideal.obj P).carrier) ≃
    {K : family Γ ⟶ (Ideal.obj (fibres P)).carrier // RestrictsIdeals K} where
  toFun I := ⟨stageIdeals I,
    (iff_of_eq (congrArg ClosedRel (changeParam_stageIdeals I))).mpr (closedRel_stageFam _)⟩
  invFun K := Ideal.encode P (ofFam K.2) ((isIdeal_iff_fibres _).mpr (isIdeal_ofFam K.1 K.2))
  left_inv I := by
    refine ideal_family_injective ((changeParam_encode _ _).trans
      (related_ext fun W a b => (related_ofFam _ a b).trans ?_))
    exact (iff_of_eq (congrArg (fun t => t.Factors (lift a b)) (changeParam_stageIdeals I))).trans
      (factors_stageFam _ a b)
  right_inv K := Subtype.ext (ideal_family_injective ((changeParam_stageIdeals _).trans
    (eq_of_holds fun W w => by
      have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have e := changeParam_encode (P := P) (ofFam K.2)
        ((isIdeal_iff_fibres _).mpr (isIdeal_ofFam K.1 K.2))
      rw [hw, factors_stageFam]
      refine Iff.trans ?_ (related_ofFam K.2 _ _)
      exact iff_of_eq (congrArg (fun t => Related t _ _) e))))

end Ideals

end InverseDiagram

end EffectiveDomainTheory
