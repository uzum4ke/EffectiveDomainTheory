import EffectiveDomainTheory.Programs.PresentationForms

/-!
# Forms of a displayed finite implemented signature (Proposition 38.10, clause (iv))

A displayed finite implemented signature over `X` is a finite diagram `D : J ⥤ 𝒯/X`. Its objects
are the presented sorts and the partial domains. Its arrows are the domain inclusions (monos into
the input sorts) and the interpretation maps.

* `DLocallyIso D D'`: after some cover `U ↠ X`, the pulled-back diagrams are naturally isomorphic
  over `U`. The forms of `D` are the diagrams locally isomorphic to it, with natural maps
  (`DFormsOf D`). A form keeps the presented sorts presentations (`isRegularEpi_of_dlocallyIso`)
  and the partial domains subobjects (`mono_of_dlocallyIso`).
* The automorphism group of the whole diagram `DAut_X(D)` (an internal group): the subgroup of
  the product of the sort-automorphism groups that commutes with every displayed arrow. If every
  object maps by a displayed mono into a sort, as each partial domain does, it embeds into the
  product of the automorphism groups of the sorts alone (`mono_sortRestrict`). It then preserves
  each domain subobject.
* Twisting every sort by the same torsor and descending the equivariant arrows gives the twisted
  diagram (`twistDiagram`), which is a form (`dlocallyIso_twistDiagram`).
* **The groupoid of right `DAut_X(D)`-torsors is equivalent to the groupoid of forms of the
  signature** (`dformsEquivalence`).
* The bundled statement of Proposition 38.10 is `FormsClassification`, proved in a topos by
  `formsClassification`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Forms

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj

variable {𝒯 : Type u} [Category.{v} 𝒯] [EffectiveTopos.ExactCategory 𝒯] {X : 𝒯}
  {J : Type v} [SmallCategory J]

namespace DPIso

theorem reindex_symm {Z Z' : Over X} {D D' : J ⥤ Over X} (h : Z' ⟶ Z) (φ : DPIso Z D D') :
    φ.symm.reindex h = (φ.reindex h).symm :=
  rfl

end DPIso

/-! ## Locally isomorphic diagrams -/

/-- `D'` is **locally isomorphic** to `D`: after some cover `U ↠ X`, the diagrams `U ×_X D` and
`U ×_X D'` are naturally isomorphic over `U`. -/
def DLocallyIso (D D' : J ⥤ Over X) : Prop :=
  ∃ (U : Over X) (φ : D ⋙ tensorLeft U ≅ D' ⋙ tensorLeft U), Epi U.hom ∧
    ∀ j, φ.hom.app j ≫ fst U (D'.obj j) = fst U (D.obj j)

/-- Each sort of a locally isomorphic diagram is locally isomorphic. -/
theorem DLocallyIso.obj {D D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) :
    LocallyIso (D.obj j) (D'.obj j) := by
  obtain ⟨U, φ, hU, hφ⟩ := h
  exact ⟨U, φ.app j, hU, hφ j⟩

/-- **The presented sorts of a form are presentations.** -/
theorem isRegularEpi_of_dlocallyIso {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω)
    {D D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) [Epi (D.obj j).hom] :
    IsRegularEpi (D'.obj j).hom :=
  isRegularEpi_of_locallyIso ρ (h.obj j)

theorem mono_whiskerLeft (U : Over X) {A B : Over X} (k : A ⟶ B) [Mono k] :
    Mono (U ◁ k) :=
  ⟨fun a b hab => by
    have h1 : a ≫ fst U A = b ≫ fst U A := by
      simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst U B) hab
    have h2 : (a ≫ snd U A) ≫ k = (b ≫ snd U A) ≫ k := by
      simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd U B) hab
    exact CartesianMonoidalCategory.hom_ext _ _ h1 ((cancel_mono k).mp h2)⟩

/-- **The partial domains of a form are subobjects**: a displayed mono stays a mono. -/
theorem mono_of_dlocallyIso {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω) {D D' : J ⥤ Over X}
    (h : DLocallyIso D D') {i j : J} (f : i ⟶ j) [Mono (D.map f)] : Mono (D'.map f) := by
  obtain ⟨U, φ, hU, -⟩ := h
  have : IsRegularEpi U.hom := isRegularEpi_of_epi ρ U.hom
  have := mono_whiskerLeft U (D.map f)
  have nat : U ◁ D.map f ≫ (φ.app j).hom = (φ.app i).hom ≫ U ◁ D'.map f :=
    φ.hom.naturality f
  have e : U ◁ D'.map f = (φ.app i).inv ≫ U ◁ D.map f ≫ (φ.app j).hom := by
    rw [nat, Iso.inv_hom_id_assoc]
  have : Mono (U ◁ D'.map f) := by
    rw [e]
    infer_instance
  exact mono_of_mono_whiskerLeft U (D'.map f)

section Local

variable {U : Over X} {D D' : J ⥤ Over X} (φ : D ⋙ tensorLeft U ≅ D' ⋙ tensorLeft U)
  (hφ : ∀ j, φ.hom.app j ≫ fst U (D'.obj j) = fst U (D.obj j))

/-- **A local isomorphism of diagrams over `U`, as a parametrized one.** -/
def dpisoOfIso : DPIso U D D' where
  app j := pisoOfIso (C := D.obj j) (C' := D'.obj j) (φ.app j) (hφ j)
  naturality {i j} f := by
    have nat : U ◁ D.map f ≫ (φ.app j).hom = (φ.app i).hom ≫ U ◁ D'.map f :=
      φ.hom.naturality f
    apply hom_ext_elem
    intro W a u
    rw [lift_whiskerRight_assoc]
    change lift (a ≫ D.map f) u ≫ localHom (φ.app j) = lift a u ≫ localHom (φ.app i) ≫ D'.map f
    rw [localHom_app, ← Category.assoc (lift a u), localHom_app, ← lift_whiskerLeft,
      Category.assoc, reassoc_of% nat, whiskerLeft_snd, Category.assoc, Category.assoc]

end Local

/-! ## The action of the automorphism group of the whole diagram -/

section Signature

variable [FinCategory J] [CartesianMonoidalCategory 𝒯] [MonoidalClosed 𝒯] {Ω : 𝒯}
  (ρ : SubobjectRepresentableBy Ω)

variable (D : J ⥤ Over X)

/-- **`DAut_X(D)` acts on each sort** through its projection to the sort-automorphism group. -/
def sortAction (j : J) : LeftAction (DAut ρ D) (D.obj j) :=
  (evalAction ρ (D.obj j)).comap (DIsom.proj ρ D D j) (fun g h => proj_mul ρ g h j)
    (proj_one ρ j)

variable {D}

theorem sortAction_smul {Z : Over X} (j : J) (g : Z ⟶ DAut ρ D) (a : Z ⟶ D.obj j) :
    (sortAction ρ D j).smul g a = lift a (𝟙 Z) ≫ ((disomEquiv ρ D D g).app j).hom := by
  rw [sortAction, LeftAction.comap_smul (hp := fun g h => proj_mul ρ g h j) (h1 := proj_one ρ j),
    evalAction_smul, disomEquiv_app]

theorem sortAction_smul_comp {W Z : Over X} (j : J) (z : W ⟶ Z) (g : Z ⟶ DAut ρ D)
    (a : W ⟶ D.obj j) :
    (sortAction ρ D j).smul (z ≫ g) a = lift a z ≫ ((disomEquiv ρ D D g).app j).hom := by
  rw [sortAction_smul, disomEquiv_comp, DPIso.reindex_app, PIso.reindex_hom,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- **Every displayed arrow is equivariant.** -/
theorem isEquivariant_map {i j : J} (f : i ⟶ j) :
    LeftAction.IsEquivariant (sortAction ρ D i) (sortAction ρ D j) (D.map f) := fun g a => by
  rw [sortAction_smul, sortAction_smul, DPIso.app_naturality, Category.assoc]

variable (D) in
/-- The restriction of `DAut_X(D)` to the automorphism groups of a set `S` of sorts. -/
def sortRestrict (S : Set J) : DAut ρ D ⟶ ∏ᶜ fun s : S => AutObj ρ (D.obj s) :=
  Pi.lift fun s => DIsom.proj ρ D D s

/-- **The automorphism group of the whole diagram is a subgroup of the product of the
sort-automorphism groups** when every object maps by a displayed mono into a sort, as each partial
domain maps into its input sort. Each projection is a group homomorphism (`proj_mul`). -/
theorem mono_sortRestrict (S : Set J)
    (dom : ∀ j, ∃ s ∈ S, ∃ m : j ⟶ s, Mono (D.map m)) : Mono (sortRestrict ρ D S) :=
  ⟨fun {Z} a b hab => by
    have hs : ∀ s : S, a ≫ DIsom.proj ρ D D s = b ≫ DIsom.proj ρ D D s := fun s => by
      have := congrArg (· ≫ Pi.π _ s) hab
      simpa only [sortRestrict, Category.assoc, Pi.lift_comp_π] using this
    apply (disomEquiv ρ D D).injective
    refine DPIso.ext (funext fun j => PIso.ext ?_)
    obtain ⟨s, hS, m, hm⟩ := dom j
    rw [← cancel_mono (D.map m), ← DPIso.naturality, ← DPIso.naturality, disomEquiv_app,
      disomEquiv_app, hs ⟨s, hS⟩]⟩

/-! ## Twisting the whole diagram -/

/-- **Twisting every sort by the same torsor and descending the equivariant arrows.** -/
abbrev twistDiagram (P : RightTorsor (DAut ρ D)) : J ⥤ Over X where
  obj j := Twist.twistObj P (sortAction ρ D j)
  map f := Twist.twistMap P _ (D.map f) (isEquivariant_map ρ f)
  map_id j := by
    rw [← cancel_epi (Twist.π _ _), Twist.π_twistMap, D.map_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  map_comp f g := by
    rw [← cancel_epi (Twist.π _ _), Twist.π_twistMap, Twist.π_twistMap_assoc, Twist.π_twistMap,
      D.map_comp, MonoidalCategory.whiskerLeft_comp_assoc]

theorem twistDiagram_map (P : RightTorsor (DAut ρ D)) {i j : J} (f : i ⟶ j) :
    (twistDiagram ρ P).map f = Twist.twistMap P _ (D.map f) (isEquivariant_map ρ f) :=
  rfl

/-- **The twisted diagram keeps the partial domains**: displayed monos stay monos. -/
theorem mono_twistDiagram_map (P : RightTorsor (DAut ρ D)) {i j : J} (f : i ⟶ j)
    [Mono (D.map f)] : Mono ((twistDiagram ρ P).map f) :=
  Twist.mono_twistMap P (sortAction ρ D i) ρ (D.map f) (isEquivariant_map ρ f)

/-- **The twisted diagram is locally the original one**, trivialized by the cover `T`. -/
theorem dlocallyIso_twistDiagram (P : RightTorsor (DAut ρ D)) :
    DLocallyIso D (twistDiagram ρ P) :=
  ⟨P.T, NatIso.ofComponents (fun j => Twist.localIso P (sortAction ρ D j) ρ) (fun f => by
      simp only [Functor.comp_map, Twist.localIso_hom]
      exact (Twist.shearπ_twistMap _ _ _ _).symm),
    P.epi, fun j => by
      simp only [NatIso.ofComponents_hom_app, Twist.localIso_hom, Twist.shearπ, lift_fst]⟩

/-- The parametrized isomorphism of diagrams `(c ↦ [t, c])` over `T`. -/
def dlocalPIso (P : RightTorsor (DAut ρ D)) : DPIso P.T D (twistDiagram ρ P) where
  app j := Twist.localPIso P (sortAction ρ D j) ρ
  naturality {i j} f := by
    apply hom_ext_elem
    intro W a t
    rw [lift_whiskerRight_assoc, Twist.localPIso_hom_app, ← Category.assoc (lift a t),
      Twist.localPIso_hom_app, Category.assoc, twistDiagram_map, Twist.π_twistMap,
      lift_whiskerLeft_assoc]

theorem dlocalPIso_app (P : RightTorsor (DAut ρ D)) (j : J) :
    (dlocalPIso ρ P).app j = Twist.localPIso P (sortAction ρ D j) ρ :=
  rfl

/-! ## The isomorphism torsor of a diagram -/

variable (D) in
/-- **The carrier of the isomorphism torsor**, an opaque copy of `DIsom_X(D, D')`: comparing
carriers never makes the kernel compute the equalizer. -/
irreducible_def DIsomT (D' : J ⥤ Over X) : Over X := DIsom ρ D D'

variable (D) in
/-- The carrier is `DIsom_X(D, D')`. -/
def disomTIso (D' : J ⥤ Over X) : DIsomT ρ D D' ≅ DIsom ρ D D' :=
  eqToIso (by rw [DIsomT_def])

variable (D) in
/-- **`DIsomT_X(D, D')` represents parametrized isomorphisms of diagrams.** -/
def disomEquivT (D' : J ⥤ Over X) {Z : Over X} : (Z ⟶ DIsomT ρ D D') ≃ DPIso Z D D' where
  toFun k := disomEquiv ρ D D' (k ≫ (disomTIso ρ D D').hom)
  invFun φ := (disomEquiv ρ D D').symm φ ≫ (disomTIso ρ D D').inv
  left_inv k := by
    simp only [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv φ := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]

theorem disomEquivT_comp {D' : J ⥤ Over X} {Z Z' : Over X} (h : Z' ⟶ Z)
    (k : Z ⟶ DIsomT ρ D D') :
    disomEquivT ρ D D' (h ≫ k) = (disomEquivT ρ D D' k).reindex h := by
  change disomEquiv ρ D D' ((h ≫ k) ≫ (disomTIso ρ D D').hom) =
    (disomEquiv ρ D D' (k ≫ (disomTIso ρ D D').hom)).reindex h
  rw [Category.assoc, disomEquiv_comp]

theorem disomEquivT_symm_comp {D' : J ⥤ Over X} {Z Z' : Over X} (h : Z' ⟶ Z)
    (φ : DPIso Z D D') :
    h ≫ (disomEquivT ρ D D').symm φ = (disomEquivT ρ D D').symm (φ.reindex h) := by
  apply (disomEquivT ρ D D').injective
  rw [disomEquivT_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (D) in
/-- The projection of the carrier to the `j`-th sort isomorphisms. -/
def projT (D' : J ⥤ Over X) (j : J) : DIsomT ρ D D' ⟶ Isom ρ (D.obj j) (D'.obj j) :=
  (disomTIso ρ D D').hom ≫ DIsom.proj ρ D D' j

theorem disomEquivT_app {D' : J ⥤ Over X} {Z : Over X} (k : Z ⟶ DIsomT ρ D D') (j : J) :
    (disomEquivT ρ D D' k).app j = isomEquiv ρ _ _ (k ≫ projT ρ D D' j) := by
  change (disomEquiv ρ D D' (k ≫ (disomTIso ρ D D').hom)).app j = _
  rw [disomEquiv_app, projT, Category.assoc]

/-- The right action `φg = φ ∘ g` of `DAut_X(D)` on `DIsom_X(D, D')`. -/
def disomAct (D' : J ⥤ Over X) : DIsomT ρ D D' ⊗ DAut ρ D ⟶ DIsomT ρ D D' :=
  (disomEquivT ρ D D').symm ((disomEquiv ρ D D (snd _ _)).trans (disomEquivT ρ D D' (fst _ _)))

theorem disomEquivT_disomAct {D' : J ⥤ Over X} {Z : Over X} (t : Z ⟶ DIsomT ρ D D')
    (g : Z ⟶ DAut ρ D) :
    disomEquivT ρ D D' (lift t g ≫ disomAct ρ D') =
      (disomEquiv ρ D D g).trans (disomEquivT ρ D D' t) := by
  rw [disomAct, disomEquivT_comp, Equiv.apply_symm_apply, DPIso.reindex_trans,
    ← disomEquiv_comp, ← disomEquivT_comp, lift_snd, lift_fst]

theorem disomEquivT_disomAct' {D' : J ⥤ Over X} :
    disomEquivT ρ D D' (disomAct ρ D') =
      (disomEquiv ρ D D (snd _ _)).trans (disomEquivT ρ D D' (fst _ _)) := by
  rw [disomAct, Equiv.apply_symm_apply]

/-- The inverse of the shear map of `DIsom_X(D, D')`: `(φ, ψ) ↦ (φ, φ⁻¹ψ)`. -/
def disomShearInv (D' : J ⥤ Over X) :
    DIsomT ρ D D' ⊗ DIsomT ρ D D' ⟶ DIsomT ρ D D' ⊗ DAut ρ D :=
  lift (fst _ _) ((disomEquiv ρ D D).symm
    ((disomEquivT ρ D D' (snd _ _)).trans (disomEquivT ρ D D' (fst _ _)).symm))

/-- **The isomorphism torsor `DIsom_X(D, D')`** of a form of the signature, with right action
`φg = φ ∘ g`. -/
abbrev disomTorsor (D' : J ⥤ Over X) (h : DLocallyIso D D') : RightTorsor (DAut ρ D) where
  T := DIsomT ρ D D'
  act := disomAct ρ D'
  act_one t := (disomEquivT ρ D D').injective (by
    rw [disomEquivT_disomAct, disomEquiv_one]
    exact DPIso.refl_trans _)
  act_mul t g h := (disomEquivT ρ D D').injective (by
    simp only [disomEquivT_disomAct]
    rw [disomEquiv_mul, DPIso.mul_def, DPIso.trans_assoc])
  epi := by
    obtain ⟨U, φ, hU, hφ⟩ := h
    exact epi_of_epi_fac (Over.w ((disomEquivT ρ D D').symm (dpisoOfIso φ hφ)))
  isIso_shear := ⟨disomShearInv ρ D', by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [disomShearInv, Category.assoc, lift_fst, Category.id_comp]
    · rw [disomShearInv, Category.assoc, lift_snd, disomEquiv_symm_comp, Category.id_comp]
      apply (disomEquiv ρ D D).injective
      rw [Equiv.apply_symm_apply, DPIso.reindex_trans, DPIso.reindex_symm, ← disomEquivT_comp,
        ← disomEquivT_comp, lift_snd, lift_fst, disomEquivT_disomAct', DPIso.trans_assoc,
        DPIso.self_trans_symm, DPIso.trans_refl], by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [disomShearInv, Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply (disomEquivT ρ D D').injective
      rw [disomShearInv, disomEquivT_disomAct, Equiv.apply_symm_apply, DPIso.trans_assoc,
        DPIso.symm_trans_self, DPIso.trans_refl]⟩

theorem disomTorsor_smul {D' : J ⥤ Over X} {Z : Over X} (h : DLocallyIso D D')
    (t : Z ⟶ DIsomT ρ D D') (g : Z ⟶ DAut ρ D) :
    disomEquivT ρ D D' ((disomTorsor ρ D' h).smul t g) =
      (disomEquiv ρ D D g).trans (disomEquivT ρ D D' t) :=
  disomEquivT_disomAct ρ t g

/-- Post-composition `DIsom_X(D, D') → DIsom_X(D, D'')` with a natural isomorphism. -/
def dpostHom {D' D'' : J ⥤ Over X} (ψ : D' ≅ D'') : DIsomT ρ D D' ⟶ DIsomT ρ D D'' :=
  (disomEquivT ρ D D'').symm ((disomEquivT ρ D D' (𝟙 _)).trans (DPIso.ofIso _ ψ))

theorem disomEquivT_dpostHom {D' D'' : J ⥤ Over X} {Z : Over X} (ψ : D' ≅ D'')
    (t : Z ⟶ DIsomT ρ D D') :
    disomEquivT ρ D D'' (t ≫ dpostHom ρ ψ) = (disomEquivT ρ D D' t).trans (DPIso.ofIso Z ψ) := by
  rw [dpostHom, disomEquivT_comp, Equiv.apply_symm_apply, DPIso.reindex_trans,
    DPIso.reindex_ofIso, ← disomEquivT_comp, Category.comp_id]

theorem disomEquivT_dpostHom' {D' D'' : J ⥤ Over X} (ψ : D' ≅ D'') :
    disomEquivT ρ D D'' (dpostHom ρ ψ) = (disomEquivT ρ D D' (𝟙 _)).trans (DPIso.ofIso _ ψ) := by
  rw [dpostHom, Equiv.apply_symm_apply]

/-- **Post-composition with an isomorphism of forms** is a morphism of isomorphism torsors. -/
def disomPost {D' D'' : J ⥤ Over X} (ψ : D' ≅ D'') (h' : DLocallyIso D D')
    (h'' : DLocallyIso D D'') : disomTorsor ρ D' h' ⟶ disomTorsor ρ D'' h'' where
  hom := dpostHom ρ ψ
  equivariant t g := (disomEquivT ρ D D'').injective (by
    rw [disomEquivT_dpostHom, disomTorsor_smul, disomTorsor_smul, disomEquivT_dpostHom,
      DPIso.trans_assoc])

theorem disomPost_hom {D' D'' : J ⥤ Over X} (ψ : D' ≅ D'') (h' : DLocallyIso D D')
    (h'' : DLocallyIso D D'') : (disomPost ρ ψ h' h'').hom = dpostHom ρ ψ :=
  rfl

theorem disomPost_eq_id {D' : J ⥤ Over X} (ψ : D' ≅ D') (hψ : ψ.hom = 𝟙 D')
    (h' h'' : DLocallyIso D D') : disomPost ρ ψ h' h'' = 𝟙 _ := by
  obtain rfl : ψ = Iso.refl D' := Iso.ext hψ
  apply RightTorsor.hom_ext
  rw [disomPost_hom, RightTorsor.id_hom]
  apply (disomEquivT ρ D D').injective
  rw [disomEquivT_dpostHom', DPIso.ofIso_refl, DPIso.trans_refl]

theorem disomPost_eq_comp {D₁ D₂ D₃ : J ⥤ Over X} (ψ : D₁ ≅ D₂) (ψ' : D₂ ≅ D₃) (ψ'' : D₁ ≅ D₃)
    (hψ : ψ''.hom = ψ.hom ≫ ψ'.hom) (h₁ : DLocallyIso D D₁) (h₂ : DLocallyIso D D₂)
    (h₃ : DLocallyIso D D₃) :
    disomPost ρ ψ'' h₁ h₃ = disomPost ρ ψ h₁ h₂ ≫ disomPost ρ ψ' h₂ h₃ := by
  obtain rfl : ψ'' = ψ ≪≫ ψ' := Iso.ext hψ
  apply RightTorsor.hom_ext
  rw [RightTorsor.comp_hom, disomPost_hom, disomPost_hom, disomPost_hom]
  apply (disomEquivT ρ D D₃).injective
  rw [disomEquivT_dpostHom, disomEquivT_dpostHom', disomEquivT_dpostHom', ← DPIso.ofIso_trans,
    DPIso.trans_assoc]

/-! ## Evaluation on every sort -/

/-- Evaluation `DIsom_X(D, D') ×_X D j → D' j` on the sort `j`. -/
def devalMap (D' : J ⥤ Over X) (j : J) : DIsomT ρ D D' ⊗ D.obj j ⟶ D'.obj j :=
  lift (fst _ _ ≫ projT ρ D D' j) (snd _ _) ≫ eval ρ (D.obj j) (D'.obj j)

theorem lift_devalMap {D' : J ⥤ Over X} {j : J} {W : Over X} (t : W ⟶ DIsomT ρ D D')
    (a : W ⟶ D.obj j) :
    lift t a ≫ devalMap ρ D' j = lift a (𝟙 W) ≫ ((disomEquivT ρ D D' t).app j).hom := by
  rw [devalMap, comp_lift_assoc, lift_fst_assoc, lift_snd, lift_eval', ← disomEquivT_app]

/-- Evaluation is constant on orbits, on every sort. -/
theorem deval_orbit_const {D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) :
    Twist.orbit₁ (disomTorsor ρ D' h) (sortAction ρ D j) ≫ devalMap ρ D' j =
      Twist.orbit₂ (disomTorsor ρ D' h) (sortAction ρ D j) ≫ devalMap ρ D' j := by
  rw [Twist.orbit_const_iff]
  intro Z t a g
  have e : lift (lift a (𝟙 Z) ≫ ((disomEquiv ρ D D g⁻¹).app j).hom) (𝟙 Z) ≫
      ((disomEquiv ρ D D g).app j).hom = a := by
    rw [disomEquiv_inv, DPIso.inv_app, PIso.inv_def, PIso.symm_hom]
    exact PIso.app_inv_hom _ _ _
  rw [lift_devalMap ρ _ (LeftAction.smul _ _ _), lift_devalMap ρ t a, disomTorsor_smul,
    DPIso.trans_app, PIso.app_trans_hom, sortAction_smul, e]

/-- **Evaluation descends on every sort** to `T ×^G D j → D' j`. -/
def devalDesc {D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) :
    (twistDiagram ρ (disomTorsor ρ D' h)).obj j ⟶ D'.obj j :=
  Twist.desc _ _ (devalMap ρ D' j) (deval_orbit_const ρ h j)

@[reassoc (attr := simp)]
theorem π_devalDesc {D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) :
    Twist.π _ _ ≫ devalDesc ρ h j = devalMap ρ D' j :=
  Twist.π_desc _ _ _ _

/-- **The descended evaluation is an isomorphism on every sort**: it is one after the cover. -/
theorem isIso_devalDesc {D' : J ⥤ Over X} (h : DLocallyIso D D') (j : J) :
    IsIso (devalDesc ρ h j) :=
  Twist.isIso_desc _ _ ρ _ _ (isIso_lift_eval ρ (projT ρ D D' j))

/-- **The descended operations satisfy the interpretation and domain equations.** -/
theorem devalDesc_naturality {D' : J ⥤ Over X} (h : DLocallyIso D D') {i j : J} (f : i ⟶ j) :
    (twistDiagram ρ (disomTorsor ρ D' h)).map f ≫ devalDesc ρ h j =
      devalDesc ρ h i ≫ D'.map f := by
  rw [← cancel_epi (Twist.π _ _), twistDiagram_map, Twist.π_twistMap_assoc, π_devalDesc,
    π_devalDesc_assoc]
  apply hom_ext_elem
  intro W t a
  rw [lift_whiskerLeft_assoc, lift_devalMap, DPIso.app_naturality, ← Category.assoc (lift t a),
    lift_devalMap, Category.assoc]

/-- **The twisted diagram of the isomorphism torsor is the form**, by evaluation. -/
def devalIso {D' : J ⥤ Over X} (h : DLocallyIso D D') :
    twistDiagram ρ (disomTorsor ρ D' h) ≅ D' :=
  NatIso.ofComponents
    (fun j => have := isIso_devalDesc ρ h j; asIso (devalDesc ρ h j))
    (fun f => devalDesc_naturality ρ h f)

/-- **Evaluation is natural in the form.** -/
theorem devalDesc_natural {D' D'' : J ⥤ Over X} (ψ : D' ≅ D'') (h' : DLocallyIso D D')
    (h'' : DLocallyIso D D'') (j : J) :
    Twist.twistTMap _ (sortAction ρ D j) (disomPost ρ ψ h' h'') ≫ devalDesc ρ h'' j =
      devalDesc ρ h' j ≫ ψ.hom.app j := by
  rw [← cancel_epi (Twist.π _ _), Twist.π_twistTMap_assoc, π_devalDesc, π_devalDesc_assoc]
  apply hom_ext_elem
  intro W t a
  rw [lift_whiskerRight_assoc, lift_devalMap, disomPost_hom, disomEquivT_dpostHom,
    DPIso.trans_app, PIso.app_trans_hom, DPIso.ofIso_app, PIso.ofIso_hom, lift_fst_assoc,
    ← Category.assoc (lift t a), lift_devalMap, Iso.app_hom]

/-! ## The tautological identification -/

/-- **`t ↦ (c ↦ [t, c])`** on every sort, from a torsor to the isomorphism torsor of its twisted
diagram. -/
def dtautological (P : RightTorsor (DAut ρ D)) :
    P ⟶ disomTorsor ρ (twistDiagram ρ P) (dlocallyIso_twistDiagram ρ P) where
  hom := (disomEquivT ρ D (twistDiagram ρ P)).symm (dlocalPIso ρ P)
  equivariant t g := (disomEquivT ρ D (twistDiagram ρ P)).injective (by
    rw [disomTorsor_smul, disomEquivT_comp, disomEquivT_comp, Equiv.apply_symm_apply]
    refine DPIso.ext (funext fun j => PIso.ext ?_)
    apply hom_ext_elem
    intro W c z
    simp only [DPIso.reindex_app, DPIso.trans_app, dlocalPIso_app, PIso.reindex_hom,
      lift_whiskerLeft_assoc, PIso.app_trans_hom, Twist.localPIso_hom_app, P.comp_smul,
      Twist.π_smul, sortAction_smul_comp])

theorem disomEquivT_dtautological {Z : Over X} (P : RightTorsor (DAut ρ D)) (t : Z ⟶ P.T) :
    disomEquivT ρ D (twistDiagram ρ P) (t ≫ (dtautological ρ P).hom) =
      (dlocalPIso ρ P).reindex t := by
  rw [dtautological, disomEquivT_comp, Equiv.apply_symm_apply]

theorem disomEquivT_dtautological' (P : RightTorsor (DAut ρ D)) :
    disomEquivT ρ D (twistDiagram ρ P) (dtautological ρ P).hom = dlocalPIso ρ P := by
  rw [dtautological, Equiv.apply_symm_apply]

/-- **Every torsor is isomorphic to the isomorphism torsor of its twisted diagram.** -/
def dtautologicalIso (P : RightTorsor (DAut ρ D)) :
    P ≅ disomTorsor ρ (twistDiagram ρ P) (dlocallyIso_twistDiagram ρ P) :=
  have := RightTorsor.isIso ρ (dtautological ρ P)
  asIso (dtautological ρ P)

/-- **The tautological identification is natural in the torsor.** -/
theorem dtautological_naturality {P Q : RightTorsor (DAut ρ D)} (u : P ⟶ Q)
    (ψ : twistDiagram ρ P ≅ twistDiagram ρ Q)
    (hψ : ∀ j, ψ.hom.app j = Twist.twistTMap P (sortAction ρ D j) u) :
    u ≫ dtautological ρ Q = dtautological ρ P ≫ disomPost ρ ψ _ _ := by
  apply RightTorsor.hom_ext
  rw [RightTorsor.comp_hom, RightTorsor.comp_hom, disomPost_hom]
  apply (disomEquivT ρ D (twistDiagram ρ Q)).injective
  rw [disomEquivT_dtautological, disomEquivT_dpostHom, disomEquivT_dtautological']
  refine DPIso.ext (funext fun j => PIso.ext ?_)
  apply hom_ext_elem
  intro W c z
  simp only [DPIso.reindex_app, DPIso.trans_app, DPIso.ofIso_app, dlocalPIso_app,
    PIso.reindex_hom, lift_whiskerLeft_assoc, Twist.localPIso_hom_app, PIso.app_trans_hom,
    PIso.ofIso_hom, lift_fst_assoc, Category.assoc, Iso.app_hom, hψ, Twist.π_twistTMap,
    lift_whiskerRight_assoc]

/-! ## The equivalence of groupoids -/

variable (D)

/-- **The forms of the signature**: diagrams locally isomorphic to `D`, with natural maps. Their
core is the groupoid of forms. -/
abbrev DFormsOf := ObjectProperty.FullSubcategory (DLocallyIso D)

/-- **Torsors to forms**: twist every sort by the torsor. -/
def twistDFunctor : RightTorsor (DAut ρ D) ⥤ DFormsOf D where
  obj P := ⟨twistDiagram ρ P, dlocallyIso_twistDiagram ρ P⟩
  map {P _} u := ObjectProperty.homMk
    { app := fun j => Twist.twistTMap P (sortAction ρ D j) u
      naturality := fun _ _ f =>
        (Twist.twistTMap_twistMap P _ u (D.map f) (isEquivariant_map ρ f)).symm }
  map_id P := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Twist.twistTMap_id P _))
  map_comp u u' :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Twist.twistTMap_comp _ _ u u'))

/-- The natural isomorphism of forms underlying an arrow of the groupoid of forms. -/
abbrev dformIso {F F' : Core (DFormsOf D)} (φ : F ⟶ F') : F.of.obj ≅ F'.of.obj :=
  (ObjectProperty.ι _).mapIso φ.iso

/-- **Forms to torsors**: `D' ↦ DIsom_X(D, D')`. -/
def disomFunctor : Core (DFormsOf D) ⥤ RightTorsor (DAut ρ D) where
  obj F := disomTorsor ρ F.of.obj F.of.property
  map φ := disomPost ρ (dformIso D φ) _ _
  map_id _ := disomPost_eq_id ρ _ rfl _ _
  map_comp _ _ := disomPost_eq_comp ρ _ _ _ rfl _ _ _

/-- **Every torsor is the isomorphism torsor of its twisted diagram** (natural). -/
def dunitIso :
    𝟭 (Core (RightTorsor (DAut ρ D))) ≅
      (twistDFunctor ρ D).core ⋙ Core.functorToCore (disomFunctor ρ D) :=
  NatIso.ofComponents
    (fun P => Core.isoMk (dtautologicalIso ρ P.of))
    (fun u => Core.hom_ext
      (dtautological_naturality ρ u.iso.hom (dformIso D ((twistDFunctor ρ D).core.map u))
        fun _ => rfl))

/-- **Evaluation identifies the twisted diagram of the isomorphism torsor with the form**
(natural). -/
def dcounitIso :
    Core.functorToCore (disomFunctor ρ D) ⋙ (twistDFunctor ρ D).core ≅ 𝟭 (Core (DFormsOf D)) :=
  NatIso.ofComponents
    (fun F => Core.isoMk (ObjectProperty.isoMk _ (devalIso ρ F.of.property)))
    (fun φ => Core.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j =>
      devalDesc_natural ρ (dformIso D φ) _ _ j))))

/-- **Proposition 38.10, for a displayed finite implemented signature**: the automorphism group
`DAut_X(D)` of its whole diagram, including the partial domains and interpretation maps, classifies
its forms. The groupoid of right `DAut_X(D)`-torsors is equivalent to the groupoid of forms. -/
def dformsEquivalence : Core (RightTorsor (DAut ρ D)) ≌ Core (DFormsOf D) :=
  CategoryTheory.Equivalence.mk (twistDFunctor ρ D).core (Core.functorToCore (disomFunctor ρ D))
    (dunitIso ρ D) (dcounitIso ρ D)

end Signature

/-! ## Proposition 38.10 -/

section Classification

variable [CartesianMonoidalCategory 𝒯] [MonoidalClosed 𝒯] {Ω : 𝒯}

/-- **Proposition 38.10**, one field for each clause, for a presentation `q : C ↠ X` of a topos
(`ρ` represents subobjects). -/
structure FormsClassification (ρ : SubobjectRepresentableBy Ω) (C : Over X)
    [IsRegularEpi C.hom] : Prop where
  /-- (i) `G = Aut_X(C)` is constructed inside the product `C^C ×_X C^C` of two endomorphism
  objects, as the equalizer of the equations `uv = vu = id`. -/
  aut_sub : Mono (Isom.ι ρ C C)
  /-- Projection to either factor is monic. -/
  aut_proj : Mono (autFst ρ (C := C)) ∧ Mono (autSnd ρ (C := C))
  /-- The first projection identifies `G` with the invertible endomorphisms. -/
  aut_invertible : ∀ {Z : Over X} (u : Z ⟶ Slice.Exp.obj ρ C C),
    (∃ g : Z ⟶ AutObj ρ C, g ≫ autFst ρ = u) ↔
      ∃ v : C ⊗ Z ⟶ C, lift (uncurry ρ u) (snd C Z) ≫ v = fst C Z ∧
        lift v (snd C Z) ≫ uncurry ρ u = fst C Z
  /-- Composition gives the group law of the internal group `G` (`GrpObj (AutObj ρ C)`). -/
  aut_mul : ∀ {Z : Over X} (g h : Z ⟶ AutObj ρ C),
    isomEquiv ρ C C (g * h) = (isomEquiv ρ C C h).trans (isomEquiv ρ C C g)
  /-- Inversion gives its inverses. -/
  aut_inv : ∀ {Z : Over X} (g : Z ⟶ AutObj ρ C), isomEquiv ρ C C g⁻¹ = (isomEquiv ρ C C g).symm
  /-- A right torsor gives the associated presentation `C_T = T ×^G C = (T ×_X C)/G ↠ X`, a form
  of `C`: epic onto `X` and locally the original presentation. -/
  twist_isForm : ∀ P : RightTorsor (AutObj ρ C), IsForm C (twistForm ρ C P)
  /-- `(t, c)g = (tg, g⁻¹c)`: the classes of `(tg, c)` and `(t, gc)` agree. -/
  twist_orbit : ∀ (P : RightTorsor (AutObj ρ C)) {Z : Over X} (t : Z ⟶ P.T)
    (g : Z ⟶ AutObj ρ C) (c : Z ⟶ C),
    lift (P.smul t g) c ≫ Twist.π P (evalAction ρ C) =
      lift t ((evalAction ρ C).smul g c) ≫ Twist.π P (evalAction ρ C)
  /-- `C_T` is the quotient `(T ×_X C)/G`: maps out of it are the maps out of `T ×_X C` constant
  on the orbits of `(t, c)g = (tg, g⁻¹c)`. -/
  twist_quotient : ∀ (P : RightTorsor (AutObj ρ C)) {B : Over X} (f : P.T ⊗ C ⟶ B),
    (∀ {Z : Over X} (t : Z ⟶ P.T) (c : Z ⟶ C) (g : Z ⟶ AutObj ρ C),
      lift (P.smul t g) ((evalAction ρ C).smul g⁻¹ c) ≫ f = lift t c ≫ f) →
    ∃! d : twistForm ρ C P ⟶ B, Twist.π P (evalAction ρ C) ≫ d = f
  /-- (ii) For a locally isomorphic presentation `C'`, `Isom_X(C, C')` is a right `G`-torsor with
  `φg = φ ∘ g`. -/
  isom_act : ∀ {C' : Over X} (h : LocallyIso C C') {Z : Over X} (t : Z ⟶ Isom ρ C C')
    (g : Z ⟶ AutObj ρ C),
    isomEquiv ρ C C' ((isomTorsor ρ C' h).smul t g) =
      (isomEquiv ρ C C g).trans (isomEquiv ρ C C' t)
  /-- Evaluation descends to `T ×^G C → C'` over `X`, an isomorphism. -/
  eval_iso : ∀ {C' : Over X} (h : LocallyIso C C'), IsIso (evalDesc ρ h)
  /-- The square of (v): the isomorphism `T ×^G C ≅ C'` commutes with the maps to `X`. -/
  eval_square : ∀ {C' : Over X} (h : LocallyIso C C'),
    (evalIso ρ h).hom.left ≫ C'.hom = (twistForm ρ C (isomTorsor ρ C' h)).hom
  /-- A form of a presentation is a presentation. -/
  form_isRegularEpi : ∀ {C' : Over X}, LocallyIso C C' → IsRegularEpi C'.hom
  /-- (iii) `t ↦ (c ↦ [t, c])` identifies a torsor with the isomorphism torsor of its form. -/
  tautological_iso : ∀ P : RightTorsor (AutObj ρ C), IsIso (tautological ρ P)
  /-- **The groupoid of locally isomorphic forms is equivalent to the groupoid of right
  `G`-torsors**, by `T ↦ C_T`. -/
  equivalence : ∃ E : Core (RightTorsor (AutObj ρ C)) ≌ Core (FormsOf C),
    ∀ P, (E.functor.obj P).of.obj = twistForm ρ C P.of
  /-- (iv) For a displayed finite implemented signature, the same holds with the automorphism
  group of its whole diagram, by twisting every sort by the same torsor. -/
  signature : ∀ (J : Type v) [SmallCategory J] [FinCategory J] (D : J ⥤ Over X),
    ∃ E : Core (RightTorsor (DAut ρ D)) ≌ Core (DFormsOf D),
      ∀ P, (E.functor.obj P).of.obj = twistDiagram ρ P.of
  /-- The automorphism group of the whole diagram is a subgroup of the product of the
  sort-automorphism groups when every object maps by a displayed mono into a sort, as the partial
  domains do. -/
  signature_subgroup : ∀ (J : Type v) [SmallCategory J] [FinCategory J] (D : J ⥤ Over X)
    (S : Set J), (∀ j, ∃ s ∈ S, ∃ m : j ⟶ s, Mono (D.map m)) → Mono (sortRestrict ρ D S)
  /-- The twisted diagram keeps the partial domains. -/
  signature_twist_domains : ∀ (J : Type v) [SmallCategory J] [FinCategory J]
    (D : J ⥤ Over X) (P : RightTorsor (DAut ρ D)) {i j : J} (f : i ⟶ j) [Mono (D.map f)],
    Mono ((twistDiagram ρ P).map f)
  /-- Every form of the signature keeps the partial domains. -/
  signature_domains : ∀ (J : Type v) [SmallCategory J] {D D' : J ⥤ Over X},
    DLocallyIso D D' → ∀ {i j : J} (f : i ⟶ j) [Mono (D.map f)], Mono (D'.map f)
  /-- Every form of the signature keeps the presented sorts. -/
  signature_sorts : ∀ (J : Type v) [SmallCategory J] {D D' : J ⥤ Over X},
    DLocallyIso D D' → ∀ (j : J) [Epi (D.obj j).hom], IsRegularEpi (D'.obj j).hom
  /-- The descended operations are those of the form: evaluation is a natural isomorphism, so the
  interpretation and domain equations hold. -/
  signature_eval : ∀ (J : Type v) [SmallCategory J] [FinCategory J] {D D' : J ⥤ Over X}
    (h : DLocallyIso D D'), ∃ e : twistDiagram ρ (disomTorsor ρ D' h) ≅ D',
      ∀ j, e.hom.app j = devalDesc ρ h j

/-- **Proposition 38.10** in a topos. -/
theorem formsClassification (ρ : SubobjectRepresentableBy Ω) (C : Over X) [IsRegularEpi C.hom] :
    FormsClassification ρ C where
  aut_sub := inferInstance
  aut_proj := ⟨inferInstance, inferInstance⟩
  aut_invertible u := factors_autObj_iff ρ u
  aut_mul g h := by rw [isomEquiv_mul, PIso.mul_def]
  aut_inv g := by rw [isomEquiv_inv, PIso.inv_def]
  twist_isForm P := isForm_twistForm ρ C P
  twist_orbit P _ t g c := Twist.π_smul P (evalAction ρ C) t g c
  twist_quotient P _ f hf := by
    have hf' := (Twist.orbit_const_iff P (evalAction ρ C) f).mpr hf
    refine ⟨Twist.desc P (evalAction ρ C) f hf', Twist.π_desc _ _ _ _, fun d hd => ?_⟩
    exact (cancel_epi (Twist.π P (evalAction ρ C))).mp (hd.trans (Twist.π_desc _ _ _ _).symm)
  isom_act h _ t g := isomTorsor_smul ρ h t g
  eval_iso h := isIso_evalDesc ρ h
  eval_square h := evalIso_hom_w ρ h
  form_isRegularEpi h := isRegularEpi_of_locallyIso ρ h
  tautological_iso _ := RightTorsor.isIso ρ _
  equivalence := ⟨formsEquivalence ρ C, fun _ => rfl⟩
  signature _ _ _ D := ⟨dformsEquivalence ρ D, fun _ => rfl⟩
  signature_subgroup _ _ _ _ S hS := mono_sortRestrict ρ S hS
  signature_twist_domains _ _ _ _ P _ _ f _ := mono_twistDiagram_map ρ P f
  signature_domains _ _ _ _ h _ _ f _ := mono_of_dlocallyIso ρ h f
  signature_sorts _ _ _ _ h j _ := isRegularEpi_of_dlocallyIso ρ h j
  signature_eval _ _ _ _ _ h := ⟨devalIso ρ h, fun _ => rfl⟩

end Classification

end EffectiveDomainTheory.Forms
