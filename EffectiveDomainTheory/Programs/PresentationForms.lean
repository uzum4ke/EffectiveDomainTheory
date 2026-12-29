import EffectiveDomainTheory.Programs.FormsTwist
import Mathlib.CategoryTheory.Core

/-!
# Forms of a naming system (Proposition 38.10)

Fix a presentation `q : C ↠ X` in a topos `𝒯` and work in `𝒯/X`.

* `LocallyIso C C'`: after some cover `U ↠ X`, `U ×_X C ≅ U ×_X C'` over `U`. The
  **locally isomorphic forms** of `C` are the presentations `C' ↠ X` locally isomorphic to it
  (`IsForm`). Their groupoid is `Core (FormsOf C)`.
* (i) `G = Aut_X(C)` (`AutObj`, an internal group) acts on `C` by evaluation (`evalAction`). A
  right torsor `T` gives the **associated presentation**
  `C_T = T ×^G C = (T ×_X C)/G ↠ X`, `(t, c)g = (tg, g⁻¹c)` (`twistForm`). It is a form of `C`,
  trivialized by the cover `T` (`isForm_twistForm`).
* (ii) For a form `C'`, `Isom_X(C, C')` is a right `G`-torsor with `φg = φ ∘ g`
  (`isomTorsor`). It is locally inhabited, and two isomorphisms differ by a unique element of `G`.
  Evaluation descends to `T ×^G C → C'` and is an isomorphism after the cover `T`, hence globally
  (`evalDesc`, `isIso_evalDesc`), over `X` (`evalIso_hom_w`).
* (iii) `t ↦ (c ↦ [t, c])` identifies a torsor with the isomorphism torsor of its form
  (`tautological`). These maps are equivariant and natural, and descent proves the inverse
  identities.
* **The groupoid of right `G`-torsors is equivalent to the groupoid of locally isomorphic forms**
  (`formsEquivalence`). A form of a presentation is a presentation (`isRegularEpi_of_locallyIso`).

The signature version, clause (iv), is in `SignatureForms`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Forms

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj

variable {𝒯 : Type u} [Category.{v} 𝒯] [EffectiveTopos.ExactCategory 𝒯] {X : 𝒯}

/-! ## Locally isomorphic objects -/

/-- `C'` is **locally isomorphic** to `C`: after some cover `U ↠ X`, `U ×_X C ≅ U ×_X C'` over
`U`. -/
def LocallyIso (C C' : Over X) : Prop :=
  ∃ (U : Over X) (φ : U ⊗ C ≅ U ⊗ C'), Epi U.hom ∧ φ.hom ≫ fst U C' = fst U C

section Local

variable {U C C' : Over X} (φ : U ⊗ C ≅ U ⊗ C') (hφ : φ.hom ≫ fst U C' = fst U C)

include hφ in
theorem inv_fst_of_hom_fst : φ.inv ≫ fst U C = fst U C' := by
  rw [Iso.inv_comp_eq, hφ]

/-- The forward map of a local isomorphism. -/
def localHom : C ⊗ U ⟶ C' := lift (snd C U) (fst C U) ≫ φ.hom ≫ snd U C'

/-- The backward map of a local isomorphism. -/
def localInv : C' ⊗ U ⟶ C := lift (snd C' U) (fst C' U) ≫ φ.inv ≫ snd U C

theorem localHom_app {W : Over X} (c : W ⟶ C) (u : W ⟶ U) :
    lift c u ≫ localHom φ = lift u c ≫ φ.hom ≫ snd U C' := by
  simp only [localHom, comp_lift_assoc, lift_snd, lift_fst]

theorem localInv_app {W : Over X} (c : W ⟶ C') (u : W ⟶ U) :
    lift c u ≫ localInv φ = lift u c ≫ φ.inv ≫ snd U C := by
  simp only [localInv, comp_lift_assoc, lift_snd, lift_fst]

include hφ in
theorem lift_localHom {W : Over X} (c : W ⟶ C) (u : W ⟶ U) :
    lift u (lift c u ≫ localHom φ) = lift u c ≫ φ.hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, hφ, lift_fst]
  · rw [lift_snd, localHom_app, Category.assoc]

include hφ in
theorem lift_localInv {W : Over X} (c : W ⟶ C') (u : W ⟶ U) :
    lift u (lift c u ≫ localInv φ) = lift u c ≫ φ.inv := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, inv_fst_of_hom_fst φ hφ, lift_fst]
  · rw [lift_snd, localInv_app, Category.assoc]

/-- **A local isomorphism over `U`, as a parametrized isomorphism.** -/
def pisoOfIso : PIso U C C' where
  hom := localHom φ
  inv := localInv φ
  hom_inv := hom_ext_elem fun c u => by
    rw [comp_lift_assoc, lift_snd, localInv_app, lift_localHom φ hφ, Category.assoc,
      Iso.hom_inv_id_assoc, lift_snd, lift_fst]
  inv_hom := hom_ext_elem fun c u => by
    rw [comp_lift_assoc, lift_snd, localHom_app, lift_localInv φ hφ, Category.assoc,
      Iso.inv_hom_id_assoc, lift_snd, lift_fst]

end Local

/-- **A form of a presentation is a presentation**: after the cover, `U ×_X C' ≅ U ×_X C ↠ U ↠ X`,
so `C' ↠ X` is epic, hence regular in a topos. -/
theorem isRegularEpi_of_locallyIso {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω) {C C' : Over X}
    [Epi C.hom] (h : LocallyIso C C') : IsRegularEpi C'.hom := by
  obtain ⟨U, φ, hU, hφ⟩ := h
  have : IsRegularEpi C.hom := isRegularEpi_of_epi ρ C.hom
  have h1 : Epi (fst U C).left := by
    change Epi (pullback.fst U.hom C.hom)
    infer_instance
  have h2 : Epi (fst U C').left := by
    have e : φ.hom.left ≫ (fst U C').left = (fst U C).left := by rw [← Over.comp_left, hφ]
    exact epi_of_epi_fac e
  have h3 : Epi ((snd U C').left ≫ C'.hom) := by
    rw [Over.w (snd U C'), ← Over.w (fst U C')]
    exact epi_comp _ _
  have : Epi C'.hom := epi_of_epi (snd U C').left C'.hom
  exact isRegularEpi_of_epi ρ C'.hom

variable [CartesianMonoidalCategory 𝒯] [MonoidalClosed 𝒯] {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω)

/-! ## The evaluation action and the associated presentation -/

variable (C : Over X)

/-- **`Aut_X(C)` acts on `C` by evaluation.** -/
def evalAction : LeftAction (AutObj ρ C) C where
  act := eval ρ C C
  one_act a := by
    rw [lift_eval', isomEquiv_one]
    exact lift_fst _ _
  mul_act g h a := by
    simp only [lift_eval']
    rw [isomEquiv_mul, PIso.mul_def, PIso.app_trans_hom]

variable {C}

theorem evalAction_smul {Z : Over X} (g : Z ⟶ AutObj ρ C) (a : Z ⟶ C) :
    (evalAction ρ C).smul g a = lift a (𝟙 Z) ≫ (isomEquiv ρ C C g).hom :=
  lift_eval' ρ g a

theorem evalAction_smul_comp {W Z : Over X} (z : W ⟶ Z) (g : Z ⟶ AutObj ρ C) (a : W ⟶ C) :
    (evalAction ρ C).smul (z ≫ g) a = lift a z ≫ (isomEquiv ρ C C g).hom := by
  rw [evalAction_smul, isomEquiv_comp, PIso.reindex_hom, lift_whiskerLeft_assoc,
    Category.id_comp]

variable (C)

/-- **The associated presentation `C_T = T ×^G C = (T ×_X C)/G ↠ X`**,
`(t, c)g = (tg, g⁻¹c)`. -/
abbrev twistForm (P : RightTorsor (AutObj ρ C)) : Over X := Twist.twistObj P (evalAction ρ C)

/-- The associated presentation is locally the original one, trivialized by the cover `T`. -/
theorem locallyIso_twistForm (P : RightTorsor (AutObj ρ C)) : LocallyIso C (twistForm ρ C P) :=
  ⟨P.T, Twist.localIso P (evalAction ρ C) ρ, P.epi, by
    rw [Twist.localIso_hom, Twist.shearπ, lift_fst]⟩

/-- **The forms of `C`**: presentations `C' ↠ X` locally isomorphic to `C`. -/
def IsForm : ObjectProperty (Over X) := fun C' => IsRegularEpi C'.hom ∧ LocallyIso C C'

/-- The category of forms of `C`, with all maps over `X`. Its core is the groupoid of forms. -/
abbrev FormsOf := (IsForm C).FullSubcategory

/-- **The associated presentation is a form**: its map to `X` is epic and it is locally `C`. -/
theorem isForm_twistForm [IsRegularEpi C.hom] (P : RightTorsor (AutObj ρ C)) :
    IsForm C (twistForm ρ C P) :=
  ⟨Twist.isRegularEpi_twistObj P (evalAction ρ C) ρ, locallyIso_twistForm ρ C P⟩

/-! ## The isomorphism torsor -/

variable {C}

/-- The right action `φg = φ ∘ g` of `Aut_X(C)` on `Isom_X(C, C')`. -/
def isomAct (C' : Over X) : Isom ρ C C' ⊗ AutObj ρ C ⟶ Isom ρ C C' :=
  (isomEquiv ρ C C').symm ((isomEquiv ρ C C (snd _ _)).trans (isomEquiv ρ C C' (fst _ _)))

theorem isomEquiv_isomAct {C' Z : Over X} (t : Z ⟶ Isom ρ C C') (g : Z ⟶ AutObj ρ C) :
    isomEquiv ρ C C' (lift t g ≫ isomAct ρ C') =
      (isomEquiv ρ C C g).trans (isomEquiv ρ C C' t) := by
  rw [isomAct, isomEquiv_comp, Equiv.apply_symm_apply, PIso.reindex_trans, ← isomEquiv_comp,
    ← isomEquiv_comp, lift_snd, lift_fst]

theorem isomEquiv_isomAct' {C' : Over X} :
    isomEquiv ρ C C' (isomAct ρ C') =
      (isomEquiv ρ C C (snd _ _)).trans (isomEquiv ρ C C' (fst _ _)) := by
  rw [isomAct, Equiv.apply_symm_apply]

/-- The inverse of the shear map of `Isom_X(C, C')`: `(φ, ψ) ↦ (φ, φ⁻¹ψ)`. -/
def isomShearInv (C' : Over X) : Isom ρ C C' ⊗ Isom ρ C C' ⟶ Isom ρ C C' ⊗ AutObj ρ C :=
  lift (fst _ _) ((isomEquiv ρ C C).symm
    ((isomEquiv ρ C C' (snd _ _)).trans (isomEquiv ρ C C' (fst _ _)).symm))

/-- **The isomorphism torsor `Isom_X(C, C')`** of a locally isomorphic presentation: locally
inhabited, with right action `φg = φ ∘ g`. Two isomorphisms differ by a unique element of `G`. -/
abbrev isomTorsor (C' : Over X) (h : LocallyIso C C') : RightTorsor (AutObj ρ C) where
  T := Isom ρ C C'
  act := isomAct ρ C'
  act_one t := (isomEquiv ρ C C').injective (by
    rw [isomEquiv_isomAct, isomEquiv_one]
    exact PIso.refl_trans _)
  act_mul t g h := (isomEquiv ρ C C').injective (by
    simp only [isomEquiv_isomAct]
    rw [isomEquiv_mul, PIso.mul_def, PIso.trans_assoc])
  epi := by
    obtain ⟨U, φ, hU, hφ⟩ := h
    exact epi_of_epi_fac (Over.w ((isomEquiv ρ C C').symm (pisoOfIso φ hφ)))
  isIso_shear := ⟨isomShearInv ρ C', by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [isomShearInv, Category.assoc, lift_fst, Category.id_comp]
    · rw [isomShearInv, Category.assoc, lift_snd, isomEquiv_symm_comp, Category.id_comp]
      apply (isomEquiv ρ C C).injective
      rw [Equiv.apply_symm_apply, PIso.reindex_trans, PIso.reindex_symm, ← isomEquiv_comp,
        ← isomEquiv_comp, lift_snd, lift_fst, isomEquiv_isomAct', PIso.trans_assoc,
        PIso.self_trans_symm, PIso.trans_refl], by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [isomShearInv, Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply (isomEquiv ρ C C').injective
      rw [isomShearInv, isomEquiv_isomAct, Equiv.apply_symm_apply, PIso.trans_assoc,
        PIso.symm_trans_self, PIso.trans_refl]⟩

theorem isomTorsor_smul {C' Z : Over X} (h : LocallyIso C C') (t : Z ⟶ Isom ρ C C')
    (g : Z ⟶ AutObj ρ C) :
    isomEquiv ρ C C' ((isomTorsor ρ C' h).smul t g) =
      (isomEquiv ρ C C g).trans (isomEquiv ρ C C' t) :=
  isomEquiv_isomAct ρ t g

/-- Post-composition `Isom_X(C, C') → Isom_X(C, C'')` with an isomorphism `C' ≅ C''`. -/
def postHom {C' C'' : Over X} (ψ : C' ≅ C'') : Isom ρ C C' ⟶ Isom ρ C C'' :=
  (isomEquiv ρ C C'').symm ((generic ρ C C').trans (PIso.ofIso _ ψ))

theorem isomEquiv_postHom {C' C'' Z : Over X} (ψ : C' ≅ C'') (t : Z ⟶ Isom ρ C C') :
    isomEquiv ρ C C'' (t ≫ postHom ρ ψ) = (isomEquiv ρ C C' t).trans (PIso.ofIso Z ψ) := by
  rw [postHom, isomEquiv_comp, Equiv.apply_symm_apply, PIso.reindex_trans, PIso.reindex_ofIso,
    ← isomEquiv_apply]

theorem isomEquiv_postHom' {C' C'' : Over X} (ψ : C' ≅ C'') :
    isomEquiv ρ C C'' (postHom ρ ψ) = (generic ρ C C').trans (PIso.ofIso _ ψ) := by
  rw [postHom, Equiv.apply_symm_apply]

/-- **Post-composition with an isomorphism of forms** is a morphism of isomorphism torsors. -/
def isomPost {C' C'' : Over X} (ψ : C' ≅ C'') (h' : LocallyIso C C') (h'' : LocallyIso C C'') :
    isomTorsor ρ C' h' ⟶ isomTorsor ρ C'' h'' where
  hom := postHom ρ ψ
  equivariant t g := (isomEquiv ρ C C'').injective (by
    rw [isomEquiv_postHom, isomTorsor_smul, isomTorsor_smul, isomEquiv_postHom,
      PIso.trans_assoc])

theorem isomPost_hom {C' C'' : Over X} (ψ : C' ≅ C'') (h' : LocallyIso C C')
    (h'' : LocallyIso C C'') : (isomPost ρ ψ h' h'').hom = postHom ρ ψ := rfl

theorem isomPost_eq_id {C' : Over X} (ψ : C' ≅ C') (hψ : ψ.hom = 𝟙 C')
    (h' h'' : LocallyIso C C') : isomPost ρ ψ h' h'' = 𝟙 _ := by
  obtain rfl : ψ = Iso.refl C' := Iso.ext hψ
  apply RightTorsor.hom_ext
  rw [isomPost_hom, RightTorsor.id_hom]
  apply (isomEquiv ρ C C').injective
  rw [isomEquiv_postHom', isomEquiv_id, PIso.ofIso_refl, PIso.trans_refl]

theorem isomPost_eq_comp {C₁ C₂ C₃ : Over X} (ψ : C₁ ≅ C₂) (ψ' : C₂ ≅ C₃) (ψ'' : C₁ ≅ C₃)
    (hψ : ψ''.hom = ψ.hom ≫ ψ'.hom) (h₁ : LocallyIso C C₁) (h₂ : LocallyIso C C₂)
    (h₃ : LocallyIso C C₃) :
    isomPost ρ ψ'' h₁ h₃ = isomPost ρ ψ h₁ h₂ ≫ isomPost ρ ψ' h₂ h₃ := by
  obtain rfl : ψ'' = ψ ≪≫ ψ' := Iso.ext hψ
  apply RightTorsor.hom_ext
  rw [RightTorsor.comp_hom, isomPost_hom, isomPost_hom, isomPost_hom]
  apply (isomEquiv ρ C C₃).injective
  rw [isomEquiv_postHom, isomEquiv_postHom', isomEquiv_postHom', ← PIso.ofIso_trans,
    PIso.trans_assoc]

/-! ## Evaluation -/

/-- Evaluation is constant on orbits: `(φ ∘ g)(g⁻¹c) = φ(c)`. -/
theorem eval_orbit_const {C' : Over X} (h : LocallyIso C C') :
    Twist.orbit₁ (isomTorsor ρ C' h) (evalAction ρ C) ≫ eval ρ C C' =
      Twist.orbit₂ (isomTorsor ρ C' h) (evalAction ρ C) ≫ eval ρ C C' := by
  rw [Twist.orbit_const_iff]
  intro Z t a g
  have e : lift (lift a (𝟙 Z) ≫ (isomEquiv ρ C C g⁻¹).hom) (𝟙 Z) ≫ (isomEquiv ρ C C g).hom =
      a := by
    rw [isomEquiv_inv, PIso.inv_def, PIso.symm_hom]
    exact PIso.app_inv_hom _ _ _
  rw [lift_eval' ρ _ (LeftAction.smul _ _ _), lift_eval' ρ t a, isomTorsor_smul,
    PIso.app_trans_hom, evalAction_smul, e]

/-- **Evaluation descends to `T ×^G C → C'`** for `T = Isom_X(C, C')`. -/
def evalDesc {C' : Over X} (h : LocallyIso C C') :
    twistForm ρ C (isomTorsor ρ C' h) ⟶ C' :=
  Twist.desc _ _ (eval ρ C C') (eval_orbit_const ρ h)

@[reassoc (attr := simp)]
theorem π_evalDesc {C' : Over X} (h : LocallyIso C C') :
    Twist.π _ _ ≫ evalDesc ρ h = eval ρ C C' :=
  Twist.π_desc _ _ _ _

/-- **The descended evaluation is an isomorphism**: it is one after the cover `T`. -/
theorem isIso_evalDesc {C' : Over X} (h : LocallyIso C C') : IsIso (evalDesc ρ h) := by
  apply Twist.isIso_desc _ _ ρ
  have := isIso_lift_eval ρ (𝟙 (Isom ρ C C'))
  simp only [Category.comp_id, lift_fst_snd, Category.id_comp] at this
  exact this

/-- **Evaluation is natural in the form.** -/
theorem evalDesc_naturality {C' C'' : Over X} (ψ : C' ≅ C'') (h' : LocallyIso C C')
    (h'' : LocallyIso C C'') :
    Twist.twistTMap _ (evalAction ρ C) (isomPost ρ ψ h' h'') ≫ evalDesc ρ h'' =
      evalDesc ρ h' ≫ ψ.hom := by
  rw [← cancel_epi (Twist.π _ _), Twist.π_twistTMap_assoc, π_evalDesc, π_evalDesc_assoc]
  apply hom_ext_elem
  intro W t c
  rw [lift_whiskerRight_assoc, lift_eval' ρ (t ≫ _) c, isomPost_hom, isomEquiv_postHom,
    PIso.app_trans_hom, PIso.ofIso_hom, lift_fst_assoc, ← Category.assoc (lift t c),
    lift_eval' ρ t c]

/-- **The form of the isomorphism torsor is the form**, by evaluation. -/
def evalIso {C' : Over X} (h : LocallyIso C C') : twistForm ρ C (isomTorsor ρ C' h) ≅ C' :=
  have := isIso_evalDesc ρ h
  asIso (evalDesc ρ h)

/-- **The square of the proof, (v)**: `T ×^G C ≅ C'` commutes with the maps to `X`. -/
theorem evalIso_hom_w {C' : Over X} (h : LocallyIso C C') :
    (evalIso ρ h).hom.left ≫ C'.hom = (twistForm ρ C (isomTorsor ρ C' h)).hom :=
  Over.w _

/-! ## The tautological identification -/

/-- **`t ↦ (c ↦ [t, c])`**, the map from a torsor to the isomorphism torsor of its form. -/
def tautological (P : RightTorsor (AutObj ρ C)) :
    P ⟶ isomTorsor ρ (twistForm ρ C P) (locallyIso_twistForm ρ C P) where
  hom := (isomEquiv ρ C (twistForm ρ C P)).symm (Twist.localPIso P (evalAction ρ C) ρ)
  equivariant t g := (isomEquiv ρ C (twistForm ρ C P)).injective (by
    rw [isomTorsor_smul, isomEquiv_comp, isomEquiv_comp, Equiv.apply_symm_apply]
    apply PIso.ext
    apply hom_ext_elem
    intro W c z
    simp only [PIso.reindex_hom, lift_whiskerLeft_assoc, PIso.app_trans_hom,
      Twist.localPIso_hom_app, P.comp_smul, Twist.π_smul, evalAction_smul_comp])

theorem isomEquiv_tautological {Z : Over X} (P : RightTorsor (AutObj ρ C)) (t : Z ⟶ P.T) :
    isomEquiv ρ C (twistForm ρ C P) (t ≫ (tautological ρ P).hom) =
      (Twist.localPIso P (evalAction ρ C) ρ).reindex t := by
  rw [tautological, isomEquiv_comp, Equiv.apply_symm_apply]

theorem isomEquiv_tautological' (P : RightTorsor (AutObj ρ C)) :
    isomEquiv ρ C (twistForm ρ C P) (tautological ρ P).hom =
      Twist.localPIso P (evalAction ρ C) ρ := by
  rw [tautological, Equiv.apply_symm_apply]

/-- **The tautological identification is natural in the torsor.** -/
theorem tautological_naturality {P Q : RightTorsor (AutObj ρ C)} (u : P ⟶ Q)
    (ψ : twistForm ρ C P ≅ twistForm ρ C Q) (hψ : ψ.hom = Twist.twistTMap P (evalAction ρ C) u) :
    u ≫ tautological ρ Q = tautological ρ P ≫ isomPost ρ ψ _ _ := by
  apply RightTorsor.hom_ext
  rw [RightTorsor.comp_hom, RightTorsor.comp_hom, isomPost_hom]
  apply (isomEquiv ρ C (twistForm ρ C Q)).injective
  rw [isomEquiv_tautological, isomEquiv_postHom, isomEquiv_tautological']
  apply PIso.ext
  apply hom_ext_elem
  intro W c z
  simp only [PIso.reindex_hom, lift_whiskerLeft_assoc, Twist.localPIso_hom_app,
    PIso.app_trans_hom, PIso.ofIso_hom, lift_fst_assoc, Category.assoc, hψ,
    Twist.π_twistTMap, lift_whiskerRight_assoc]

/-- **Every torsor is isomorphic to the isomorphism torsor of its form.** -/
def tautologicalIso (P : RightTorsor (AutObj ρ C)) :
    P ≅ isomTorsor ρ (twistForm ρ C P) (locallyIso_twistForm ρ C P) :=
  have := RightTorsor.isIso ρ (tautological ρ P)
  asIso (tautological ρ P)

/-! ## The equivalence of groupoids -/

variable (C)

/-- **Torsors to forms**: `T ↦ C_T = T ×^G C`. -/
def twistFunctor [IsRegularEpi C.hom] : RightTorsor (AutObj ρ C) ⥤ FormsOf C where
  obj P := ⟨twistForm ρ C P, isForm_twistForm ρ C P⟩
  map {P _} u := ObjectProperty.homMk (Twist.twistTMap P (evalAction ρ C) u)
  map_id P := ObjectProperty.hom_ext _ (Twist.twistTMap_id P _)
  map_comp u u' := ObjectProperty.hom_ext _ (Twist.twistTMap_comp _ _ u u')

/-- The isomorphism of forms underlying an arrow of the groupoid of forms. -/
abbrev formIso {F F' : Core (FormsOf C)} (φ : F ⟶ F') : F.of.obj ≅ F'.of.obj :=
  (ObjectProperty.ι _).mapIso φ.iso

/-- **Forms to torsors**: `C' ↦ Isom_X(C, C')`. -/
def isomFunctor : Core (FormsOf C) ⥤ RightTorsor (AutObj ρ C) where
  obj F := isomTorsor ρ F.of.obj F.of.property.2
  map φ := isomPost ρ (formIso C φ) _ _
  map_id _ := isomPost_eq_id ρ _ rfl _ _
  map_comp _ _ := isomPost_eq_comp ρ _ _ _ rfl _ _ _

variable [IsRegularEpi C.hom]

/-- **Every torsor is the isomorphism torsor of its form** (natural in the torsor). -/
def unitIso :
    𝟭 (Core (RightTorsor (AutObj ρ C))) ≅
      (twistFunctor ρ C).core ⋙ Core.functorToCore (isomFunctor ρ C) :=
  NatIso.ofComponents
    (fun P => Core.isoMk (tautologicalIso ρ P.of))
    (fun u => Core.hom_ext
      (tautological_naturality ρ u.iso.hom (formIso C ((twistFunctor ρ C).core.map u)) rfl))

/-- **Evaluation identifies the form of the isomorphism torsor with the form** (natural). -/
def counitIso :
    Core.functorToCore (isomFunctor ρ C) ⋙ (twistFunctor ρ C).core ≅ 𝟭 (Core (FormsOf C)) :=
  NatIso.ofComponents
    (fun F => Core.isoMk (ObjectProperty.isoMk _ (evalIso ρ F.of.property.2)))
    (fun φ => Core.hom_ext (ObjectProperty.hom_ext _ (evalDesc_naturality ρ (formIso C φ) _ _)))

/-- **Proposition 38.10**: the internal group `G = Aut_X(C)` classifies the locally isomorphic
forms of the presentation `C ↠ X`. The groupoid of right `G`-torsors is equivalent to the groupoid
of forms, by `T ↦ C_T = T ×^G C`. -/
def formsEquivalence : Core (RightTorsor (AutObj ρ C)) ≌ Core (FormsOf C) :=
  CategoryTheory.Equivalence.mk (twistFunctor ρ C).core (Core.functorToCore (isomFunctor ρ C))
    (unitIso ρ C) (counitIso ρ C)

end EffectiveDomainTheory.Forms
