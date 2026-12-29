import EffectiveDomainTheory.PartialFunctions.HomObjects

/-!
# Directed-cover completion on hom-objects (Lemma 16.2, Theorem 16.3)

Lemma 16.2 and Theorem 16.3 are uniform in parameters: the constructions use power objects,
images and their slice versions, so all equalities hold in slices. This file states them on
hom-objects.

The monotone codes `f : P → D` that respect the covers in every context form a subobject of
`D^P`. The condition is first order: for every index `c` and every bound `z`, if `f(p) ≤ z`
for all `p ∈ I_c` then `f(ℓ c) ≤ z`. A family over `Γ` satisfies it exactly when the
corresponding monotone map `P → D^Γ` respects the covers. Lemma 16.2 for the target `D^Γ`
is therefore the family version of Lemma 16.2 for `D`. Restriction along `η_C` is an
isomorphism of Ω-categories

  `Sc(D_C(P), D) ≅ Cov(P, D)`,

natural in the target. The observed version, Theorem 16.3, is

  `C(D_C(P), E) ≅ {f ∈ Cov(P, E) | V f ∈ O_P uniformly for V ∈ O_E}`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaCat Ideal

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Postcomposition on Scott function objects -/

namespace Scott

variable {B D E : Ideal.Algebra ρ}

private def postArrow (k : D ⟶ E) : (functionObject B D).carrier ⟶ (functionObject B E).carrier :=
  ofPower (toPower (B := B) (D := D) (𝟙 _) ≫ powerMap _ k)

private theorem valueAt_postArrow (k : D ⟶ E) (F : Γ ⟶ (functionObject B D).carrier)
    (x : Γ ⟶ B.A.carrier) : valueAt B E (F ≫ postArrow k) x = valueAt B D F x ≫ k.f.arrow := by
  rw [postArrow, valueAt_ofPower]
  change powerAt F (x ≫ (toPower (𝟙 _)).f.arrow ≫ Code.post k.f.arrow) = _
  rw [← Category.assoc, powerAt_post, powerAt_toPower, Category.comp_id]

variable (B) in
/-- Postcomposition `D^B → E^B` of Scott function objects with a Scott map. -/
def post (k : D ⟶ E) : functionObject B D ⟶ functionObject B E :=
  OmegaFunctor.ofArrow (postArrow k) fun T F G h => (pointwise_iff ..).mpr fun U e x => by
    rw [← Category.assoc, valueAt_postArrow, ← Category.assoc, valueAt_postArrow]
    exact k.f.map_rel ((pointwise_iff ..).mp h e x)

@[simp] theorem valueAt_post (k : D ⟶ E) (F : Γ ⟶ (functionObject B D).carrier)
    (x : Γ ⟶ B.A.carrier) : valueAt B E (F ≫ (post B k).arrow) x = valueAt B D F x ≫ k.f.arrow :=
  valueAt_postArrow k F x

end Scott

namespace CoverPresentation

variable (X : CoverPresentation ρ) (D : Ideal.Algebra ρ)

/-! ## The subobject of cover-respecting codes -/

/-- The monotone codes `P → D`. -/
abbrev monoCodes : C := (functorLocus X.base D.A : C)

private abbrev boundContext : C := (X.index ⊗ D.A.carrier) ⊗ monoCodes X D

/-- `p ∈ I_c`, for `p` and `((c, z), f)`. -/
private def memCover : Subobject (X.base.carrier ⊗ boundContext X D) :=
  pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ X.cover)) (Ideal.family X.base)

/-- `f(p) ≤ z`, for `p` and `((c, z), f)`. -/
private def belowBound : Subobject (X.base.carrier ⊗ boundContext X D) :=
  pull (lift (evalAt (P := X.base) (Q := D.A) (fst _ _)
      (snd _ _ ≫ snd _ _ ≫ (functorLocus X.base D.A).arrow))
    (snd _ _ ≫ fst _ _ ≫ snd _ _)) D.A.matrix

/-- `z` bounds `f[I_c]`. -/
private def bounded : Subobject (boundContext X D) :=
  includesOn ρ X.base.carrier (memCover X D) (belowBound X D)

/-- `f(ℓ c) ≤ z`. -/
private def endpointBelow : Subobject (boundContext X D) :=
  pull (lift (evalAt (P := X.base) (Q := D.A) (fst _ _ ≫ fst _ _ ≫ X.endpoint)
      (snd _ _ ≫ (functorLocus X.base D.A).arrow)) (fst _ _ ≫ snd _ _)) D.A.matrix

/-- `Cov(P, D) ↪ Pos(P, D)`: the monotone codes respecting the covers, in every context. -/
def coverLocus : Subobject (monoCodes X D) :=
  includesOn ρ (X.index ⊗ D.A.carrier) (bounded X D) (endpointBelow X D)

variable {X D}

private theorem factors_bounded (a : T ⟶ X.index ⊗ D.A.carrier) (f : T ⟶ monoCodes X D) :
    (bounded X D).Factors (lift a f) ↔ ∀ ⦃S : C⦄ (d : S ⟶ T) (p : S ⟶ X.base.carrier),
      Ideal.Mem X.base p (d ≫ (a ≫ fst _ _) ≫ X.cover) →
        D.A.relates (evalAt p (d ≫ f ≫ (functorLocus X.base D.A).arrow)) (d ≫ a ≫ snd _ _) := by
  rw [bounded, holds_includesOn]
  simp only [memCover, belowBound, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
    comp_evalAt, lift_fst_assoc, Category.assoc]

theorem factors_coverLocus (F : Γ ⟶ monoCodes X D) :
    (coverLocus X D).Factors F ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ X.index) (z : T ⟶ D.A.carrier),
      (∀ ⦃S : C⦄ (d : S ⟶ T) (p : S ⟶ X.base.carrier), Ideal.Mem X.base p (d ≫ c ≫ X.cover) →
        D.A.relates (evalAt p (d ≫ e ≫ F ≫ (functorLocus X.base D.A).arrow)) (d ≫ z)) →
      D.A.relates (evalAt (c ≫ X.endpoint) (e ≫ F ≫ (functorLocus X.base D.A).arrow)) z := by
  rw [coverLocus, holds_includesOn]
  have hE {T' : C} (a : T' ⟶ X.index ⊗ D.A.carrier) (f : T' ⟶ monoCodes X D) :
      (endpointBelow X D).Factors (lift a f) ↔ D.A.relates
        (evalAt ((a ≫ fst _ _) ≫ X.endpoint) (f ≫ (functorLocus X.base D.A).arrow))
        (a ≫ snd _ _) := by
    simp only [endpointBelow, holds_pull, comp_lift, comp_evalAt, lift_fst_assoc,
      lift_snd_assoc, Category.assoc]
  constructor
  · intro h T e c z hz
    have := (hE _ _).mp (h e (lift c z) ((factors_bounded _ _).mpr (by
      simpa only [lift_fst, lift_snd, Category.assoc] using hz)))
    simpa only [lift_fst, lift_snd, Category.assoc] using this
  · intro h T e a ha
    apply (hE _ _).mpr
    have := h e (a ≫ fst _ _) (a ≫ snd _ _) (by
      simpa only [Category.assoc] using (factors_bounded _ _).mp ha)
    simpa only [Category.assoc] using this

/-! ## Families respecting covers are cover-respecting maps into the power -/

/-- A family of monotone maps respects the covers in every context exactly when the
corresponding monotone map `P → D^Γ` respects the covers. -/
theorem factors_coverLocus_iff (F : Γ ⟶ monoCodes X D) :
    (coverLocus X D).Factors F ↔ X.Respects (D := powerDcpo Γ D)
      (transposeMap (F ≫ (functorLocus X.base D.A).arrow) (Subobject.factors_comp_arrow F)) := by
  rw [factors_coverLocus]
  constructor
  · intro h T c
    apply (power_relates ..).mpr
    intro T' e γ
    have hs := (powerAt_pushSup_le (D := D)
      (transposeMap (F ≫ (functorLocus X.base D.A).arrow) (Subobject.factors_comp_arrow F))
      (e ≫ c ≫ X.cover) γ _).mp (D.A.refl _)
    have key := h γ (e ≫ c) _ fun S d p hp => by
      have := hs d p (by simpa only [Category.assoc] using hp)
      rwa [transposeMap_arrow, powerAt_transpose, Category.assoc] at this
    rw [transposeMap_arrow, ← Category.assoc, ← Category.assoc, powerAt_transpose]
    simpa only [Category.assoc, OmegaFunctor.arrow_comp] using key
  · intro h T e c z hz
    have h1 := (power_relates ..).mp (h c) (𝟙 T) e
    have h2 := (powerAt_pushSup_le (D := D)
      (transposeMap (F ≫ (functorLocus X.base D.A).arrow) (Subobject.factors_comp_arrow F))
      (c ≫ X.cover) e z).mpr fun S d p hp => by
        rw [transposeMap_arrow, powerAt_transpose, Category.assoc]
        exact hz d p hp
    simp only [Category.id_comp] at h1
    rw [transposeMap_arrow, ← Category.assoc, ← Category.assoc, powerAt_transpose] at h1
    refine D.A.trans (by simpa only [Category.assoc] using h1) ?_
    simpa only [Category.assoc, OmegaFunctor.arrow_comp] using h2

/-- Naturality of Lemma 16.2 (external) in the target: restriction commutes with
postcomposition. -/
theorem restrictIso_comp {E : Ideal.Algebra ρ} (g : X.dcpo ⟶ D) (k : D ⟶ E) :
    (X.restrictIso E (g ≫ k)).val = (X.restrictIso D g).val ≫ k.f :=
  (Category.assoc ..).symm

/-- `factors_coverLocus_iff` for any monotone map with the transposed code. -/
theorem factors_coverLocus_iff' (F : Γ ⟶ monoCodes X D) (h : X.base ⟶ power Γ D.A)
    (hh : h.arrow = transpose (F ≫ (functorLocus X.base D.A).arrow)) :
    (coverLocus X D).Factors F ↔ X.Respects (D := powerDcpo Γ D) h := by
  have e : h = transposeMap _ (Subobject.factors_comp_arrow F) := OmegaFunctor.ext hh
  subst e
  exact factors_coverLocus_iff F

/-- Restricting along a Scott map preserves cover respect. -/
theorem respects_post {E : Ideal.Algebra ρ} {f : X.base ⟶ D.A} (hf : X.Respects f)
    (k : D ⟶ E) : X.Respects (f ≫ k.f) := by
  intro T c
  have h := k.f.map_rel (hf c)
  have e1 : Ideal.completionFunctor.map (f ≫ k.f) ≫ E.a =
      Ideal.completionFunctor.map f ≫ D.a ≫ k.f := by
    rw [Functor.map_comp, Category.assoc, k.h]
  rw [e1]
  simpa only [OmegaFunctor.arrow_comp, Category.assoc] using h

/-! ## The hom-object of cover-respecting maps -/

variable (X D)

/-- The code of a member of `Cov(P, D)`. -/
abbrev coverCode : (coverLocus X D : C) ⟶ FunctionSpace X.base D.A :=
  (coverLocus X D).arrow ≫ (functorLocus X.base D.A).arrow

/-- The hom-object `Cov(P, D)` of monotone maps respecting the covers, ordered pointwise. -/
abbrev coverHomObject : OmegaCat ρ := pointwise (coverCode X D)

theorem coverHomObject_separated : (coverHomObject X D).IsSeparated :=
  pointwise_separated (algebra_separated D) _

/-- The value `F(p)` of a family of cover-respecting maps. -/
abbrev coverValue (F : Γ ⟶ (coverHomObject X D).carrier) (x : Γ ⟶ X.base.carrier) :
    Γ ⟶ D.A.carrier :=
  evalAt x (F ≫ coverCode X D)

variable {X D}

theorem coverHomObject_relates (F G : Γ ⟶ (coverHomObject X D).carrier) :
    (coverHomObject X D).relates F G ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.base.carrier),
      D.A.relates (coverValue X D (e ≫ F) x) (coverValue X D (e ≫ G) x) := by
  rw [pointwise_relates]
  simp only [coverValue, Category.assoc]

theorem coverHomObject_ext {F G : Γ ⟶ (coverHomObject X D).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.base.carrier),
      coverValue X D (e ≫ F) x = coverValue X D (e ≫ G) x) : F = G :=
  pointwise_ext fun _ e x => by simpa only [coverValue, Category.assoc] using h e x

theorem coverCode_monotone (F : Γ ⟶ (coverHomObject X D).carrier) :
    (functorLocus X.base D.A).Factors (F ≫ coverCode X D) := by
  rw [coverCode, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

/-- A family of cover-respecting maps `P → D` over `Γ` as a monotone map `P → D^Γ`. -/
def toPowerCover (F : Γ ⟶ (coverHomObject X D).carrier) : X.base ⟶ power Γ D.A :=
  transposeMap (F ≫ coverCode X D) (coverCode_monotone F)

theorem powerAt_toPowerCover (F : Γ ⟶ (coverHomObject X D).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.base.carrier) :
    powerAt γ (x ≫ (toPowerCover F).arrow) = coverValue X D (γ ≫ F) x := by
  rw [toPowerCover, transposeMap_arrow, powerAt_transpose, coverValue, Category.assoc]

/-- The corresponding map into the power respects the covers. -/
theorem respects_toPowerCover (F : Γ ⟶ (coverHomObject X D).carrier) :
    X.Respects (D := powerDcpo Γ D) (toPowerCover F) := by
  have h := (factors_coverLocus_iff (F ≫ (coverLocus X D).arrow)).mp
    (Subobject.factors_comp_arrow F)
  have e : toPowerCover F = transposeMap ((F ≫ (coverLocus X D).arrow) ≫
      (functorLocus X.base D.A).arrow) (Subobject.factors_comp_arrow _) :=
    OmegaFunctor.ext (by rw [toPowerCover, transposeMap_arrow, transposeMap_arrow,
      Category.assoc])
  rw [e]
  exact h

/-- A cover-respecting monotone map `P → D^Γ` as a family over `Γ`. -/
def ofPowerCover (h : X.base ⟶ power Γ D.A) (hr : X.Respects (D := powerDcpo Γ D) h) :
    Γ ⟶ (coverHomObject X D).carrier :=
  (coverLocus X D).factorThru ((functorLocus X.base D.A).factorThru _ (untranspose_monotone h))
    ((factors_coverLocus_iff _).mpr (by
      have e : transposeMap ((functorLocus X.base D.A).factorThru _ (untranspose_monotone h) ≫
          (functorLocus X.base D.A).arrow) (Subobject.factors_comp_arrow _) = h :=
        OmegaFunctor.ext (by
          rw [transposeMap_arrow, Subobject.factorThru_arrow, transpose_untranspose])
      rw [e]
      exact hr))

theorem ofPowerCover_code (h : X.base ⟶ power Γ D.A) (hr : X.Respects (D := powerDcpo Γ D) h) :
    ofPowerCover h hr ≫ coverCode X D = untranspose h.arrow := by
  rw [ofPowerCover, coverCode, ← Category.assoc, Subobject.factorThru_arrow,
    Subobject.factorThru_arrow]

theorem coverValue_ofPowerCover (h : X.base ⟶ power Γ D.A)
    (hr : X.Respects (D := powerDcpo Γ D) h) (γ : Δ ⟶ Γ) (x : Δ ⟶ X.base.carrier) :
    coverValue X D (γ ≫ ofPowerCover h hr) x = powerAt γ (x ≫ h.arrow) := by
  rw [coverValue, Category.assoc, ofPowerCover_code, evalAt_untranspose]

@[simp] theorem toPowerCover_ofPowerCover (h : X.base ⟶ power Γ D.A)
    (hr : X.Respects (D := powerDcpo Γ D) h) : toPowerCover (ofPowerCover h hr) = h :=
  OmegaFunctor.ext (by
    rw [toPowerCover, transposeMap_arrow, ofPowerCover_code, transpose_untranspose])

@[simp] theorem ofPowerCover_toPowerCover (F : Γ ⟶ (coverHomObject X D).carrier) :
    ofPowerCover (toPowerCover F) (respects_toPowerCover F) = F :=
  coverHomObject_ext fun _ e x => by rw [coverValue_ofPowerCover, powerAt_toPowerCover]

/-- The correspondence preserves and reflects the pointwise order. -/
theorem toPowerCover_le_iff (F G : Γ ⟶ (coverHomObject X D).carrier) :
    toPowerCover F ≤ toPowerCover G ↔ (coverHomObject X D).relates F G := by
  rw [coverHomObject_relates, toPowerCover, toPowerCover, transposeMap_le_iff]
  simp only [coverValue, Category.assoc]

/-! ## Lemma 16.2 on hom-objects -/

variable (X D)

private def homRestrictArrow :
    (Scott.functionObject X.dcpo D).carrier ⟶ (coverHomObject X D).carrier :=
  ofPowerCover (X.unitHom ≫ (Scott.toPower (B := X.dcpo) (D := D) (𝟙 _)).f) (X.respects_comp _)

variable {X D}

private theorem coverValue_homRestrictArrow (F : Γ ⟶ (Scott.functionObject X.dcpo D).carrier)
    (x : Γ ⟶ X.base.carrier) :
    coverValue X D (F ≫ homRestrictArrow X D) x =
      Scott.valueAt X.dcpo D F (x ≫ X.unitHom.arrow) := by
  rw [homRestrictArrow, coverValue_ofPowerCover, OmegaFunctor.arrow_comp, ← Category.assoc]
  exact (Scott.powerAt_toPower (𝟙 _) F (x ≫ X.unitHom.arrow)).trans (by rw [Category.comp_id])

variable (X D)

/-- Restriction along `η_C : P → D_C(P)` on hom-objects. -/
def restrict : Scott.functionObject X.dcpo D ⟶ coverHomObject X D :=
  OmegaFunctor.ofArrow (homRestrictArrow X D) fun T F G h => (coverHomObject_relates ..).mpr
    fun U e x => by
      rw [← Category.assoc, coverValue_homRestrictArrow, ← Category.assoc,
        coverValue_homRestrictArrow]
      exact (Scott.pointwise_iff ..).mp h e _

variable {X D}

/-- The restriction of a family of Scott maps is its value on generators. -/
@[simp] theorem coverValue_restrict (F : Γ ⟶ (Scott.functionObject X.dcpo D).carrier)
    (x : Γ ⟶ X.base.carrier) :
    coverValue X D (F ≫ (restrict X D).arrow) x =
      Scott.valueAt X.dcpo D F (x ≫ X.unitHom.arrow) :=
  coverValue_homRestrictArrow F x

theorem toPowerCover_restrict (F : Γ ⟶ (Scott.functionObject X.dcpo D).carrier) :
    toPowerCover (F ≫ (restrict X D).arrow) = X.unitHom ≫ (Scott.toPower F).f :=
  OmegaFunctor.ext (power_ext fun T e γ => by
    rw [powerAt_toPowerCover, ← Category.assoc, coverValue_restrict, OmegaFunctor.arrow_comp,
      ← Category.assoc e]
    exact (Scott.powerAt_toPower F γ (e ≫ X.unitHom.arrow)).symm)

variable (X D)

private def homExtendArrow :
    (coverHomObject X D).carrier ⟶ (Scott.functionObject X.dcpo D).carrier :=
  Scott.ofPower (X.extension (D := powerDcpo _ D) (toPowerCover (X := X) (D := D) (𝟙 _))
    (respects_toPowerCover _))

private theorem homExtendArrow_restrict : homExtendArrow X D ≫ (restrict X D).arrow = 𝟙 _ :=
  coverHomObject_ext fun T e x => by
    rw [Category.comp_id, ← Category.assoc, coverValue_restrict, homExtendArrow,
      Scott.valueAt_ofPower, Category.assoc, ← OmegaFunctor.arrow_comp, unit_extension,
      powerAt_toPowerCover, Category.comp_id]

private theorem restrict_reflects ⦃T : C⦄ (F G : T ⟶ (Scott.functionObject X.dcpo D).carrier)
    (h : (coverHomObject X D).relates (F ≫ (restrict X D).arrow) (G ≫ (restrict X D).arrow)) :
    (Scott.functionObject X.dcpo D).relates F G := by
  rw [← Scott.toPower_le_iff]
  apply le_of_unit_le
  rw [← toPowerCover_restrict, ← toPowerCover_restrict]
  exact (toPowerCover_le_iff _ _).mpr h

/-- **Lemma 16.2 on hom-objects.** Restriction along `η_C` is an isomorphism of Ω-categories
between the Scott maps `D_C(P) → D` and the monotone maps `P → D` respecting the covers. -/
def coverHomIso : Scott.functionObject X.dcpo D ≅ coverHomObject X D :=
  isoOfSection (restrict X D) (pointwise_separated (algebra_separated D) _) (homExtendArrow X D)
    (homExtendArrow_restrict X D) (restrict_reflects X D)

@[simp] theorem coverHomIso_hom : (coverHomIso X D).hom = restrict X D := rfl

/-! ### Naturality in the target -/

variable {E : Ideal.Algebra ρ}

private def coverPostArrow (k : D ⟶ E) :
    (coverHomObject X D).carrier ⟶ (coverHomObject X E).carrier :=
  ofPowerCover (toPowerCover (X := X) (D := D) (𝟙 _) ≫ (powerMap _ k).f)
    (respects_post (respects_toPowerCover _) (powerMap _ k))

variable {X D}

private theorem coverValue_coverPostArrow (k : D ⟶ E) (F : Γ ⟶ (coverHomObject X D).carrier)
    (x : Γ ⟶ X.base.carrier) :
    coverValue X E (F ≫ coverPostArrow X D k) x = coverValue X D F x ≫ k.f.arrow := by
  rw [coverPostArrow, coverValue_ofPowerCover, OmegaFunctor.arrow_comp, powerMap_arrow,
    ← Category.assoc, powerAt_post, powerAt_toPowerCover, Category.comp_id]

variable (X) in
/-- Postcomposition `Cov(P, D) → Cov(P, E)` with a Scott map. -/
def coverPost (k : D ⟶ E) : coverHomObject X D ⟶ coverHomObject X E :=
  OmegaFunctor.ofArrow (coverPostArrow X D k) fun T F G h => (coverHomObject_relates ..).mpr
    fun U e x => by
      rw [← Category.assoc, coverValue_coverPostArrow, ← Category.assoc,
        coverValue_coverPostArrow]
      exact k.f.map_rel ((coverHomObject_relates ..).mp h e x)

@[simp] theorem coverValue_coverPost (k : D ⟶ E) (F : Γ ⟶ (coverHomObject X D).carrier)
    (x : Γ ⟶ X.base.carrier) :
    coverValue X E (F ≫ (coverPost X k).arrow) x = coverValue X D F x ≫ k.f.arrow :=
  coverValue_coverPostArrow k F x

/-- Naturality of Lemma 16.2 on hom-objects in the target: `(k ∘ g) ∘ η_C = k ∘ (g ∘ η_C)`. -/
theorem coverHomIso_naturality (k : D ⟶ E) :
    Scott.post X.dcpo k ≫ (coverHomIso X E).hom = (coverHomIso X D).hom ≫ coverPost X k := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine coverHomObject_ext fun T e x => ?_
  rw [← Category.assoc, coverHomIso_hom, coverValue_restrict, ← Category.assoc,
    coverValue_coverPost, coverHomIso_hom, coverValue_restrict]
  exact Scott.valueAt_post k e (x ≫ X.unitHom.arrow)

end CoverPresentation

/-! ## Theorem 16.3 on hom-objects -/

namespace ObservedPresentation

variable (X : ObservedPresentation ρ σ) (E : ObservedDcpo ρ σ)

/-- `(P, O_P)` as an observed preorder. -/
abbrev obsBase : ObservedPreorder ρ σ := ⟨X.pres.base, X.obs, X.isObservation⟩

/-- `E` as an observed preorder. -/
abbrev target : ObservedPreorder ρ σ := ObservedDcpo.toObservedPreorder.obj E

/-- The maps of observed preorders `(P, O_P) → (E, O_E)` respecting the covers, in every
context. -/
def obsCoverLocus : Subobject (ObservedPreorder.homLocus (obsBase X) (target E) : C) :=
  pull (ObservedPreorder.homLocus (obsBase X) (target E)).arrow (X.pres.coverLocus E.dcpo)

/-- The code of a member of the hom-object of Theorem 16.3. -/
abbrev obsCoverCode : (obsCoverLocus X E : C) ⟶ FunctionSpace X.pres.base E.dcpo.A :=
  (obsCoverLocus X E).arrow ≫ ObservedPreorder.homCode (obsBase X) (target E)

/-- The hom-object of Theorem 16.3: monotone maps `P → E` respecting the covers with
`V f ∈ O_P` uniformly for `V ∈ O_E`, ordered pointwise. -/
abbrev obsCoverHomObject : OmegaCat ρ := pointwise (obsCoverCode X E)

theorem obsCoverHomObject_separated : (obsCoverHomObject X E).IsSeparated :=
  pointwise_separated (algebra_separated E.dcpo) _

/-- The value `F(p)` of a family. -/
abbrev obsCoverValue (F : Γ ⟶ (obsCoverHomObject X E).carrier) (x : Γ ⟶ X.pres.base.carrier) :
    Γ ⟶ E.dcpo.A.carrier :=
  evalAt x (F ≫ obsCoverCode X E)

variable {X E}

theorem obsCoverHomObject_relates (F G : Γ ⟶ (obsCoverHomObject X E).carrier) :
    (obsCoverHomObject X E).relates F G ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.pres.base.carrier),
      E.dcpo.A.relates (obsCoverValue X E (e ≫ F) x) (obsCoverValue X E (e ≫ G) x) := by
  rw [pointwise_relates]
  simp only [obsCoverValue, Category.assoc]

theorem obsCoverHomObject_ext {F G : Γ ⟶ (obsCoverHomObject X E).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.pres.base.carrier),
      obsCoverValue X E (e ≫ F) x = obsCoverValue X E (e ≫ G) x) : F = G :=
  pointwise_ext fun _ e x => by simpa only [obsCoverValue, Category.assoc] using h e x

theorem factors_obsCoverLocus
    (G : Γ ⟶ (ObservedPreorder.homLocus (obsBase X) (target E) : C)) :
    (obsCoverLocus X E).Factors G ↔
      (X.pres.coverLocus E.dcpo).Factors (G ≫ (ObservedPreorder.homLocus _ _).arrow) := by
  rw [obsCoverLocus, holds_pull]

/-- The underlying family of maps of observed preorders. -/
abbrev obsFamily (F : Γ ⟶ (obsCoverHomObject X E).carrier) :
    Γ ⟶ (ObservedPreorder.homObject (obsBase X) (target E)).carrier :=
  F ≫ (obsCoverLocus X E).arrow

/-- The power `E^Γ` as the target of Theorem 16.3. -/
abbrev PowerObsMap (X : ObservedPresentation ρ σ) (Γ : C) (E : ObservedDcpo ρ σ) :=
  {f : X.pres.base ⟶ (ObservedDcpo.powerObs Γ E).dcpo.A // X.IsObsMap (ObservedDcpo.powerObs Γ E) f}

theorem respects_iff (G : Γ ⟶ (ObservedPreorder.homObject (obsBase X) (target E)).carrier) :
    (X.pres.coverLocus E.dcpo).Factors (G ≫ (ObservedPreorder.homLocus _ _).arrow) ↔
      X.pres.Respects (D := powerDcpo Γ E.dcpo) (ObservedPreorder.toPowerHom G).map :=
  CoverPresentation.factors_coverLocus_iff' _ (ObservedPreorder.toPowerHom G).map (by
    change transpose (G ≫ ObservedPreorder.homCode _ _) = _
    rw [Category.assoc])

/-- A family of maps respecting the covers is an observation map into the power. -/
def toPowerObs (F : Γ ⟶ (obsCoverHomObject X E).carrier) : PowerObsMap X Γ E :=
  ⟨(ObservedPreorder.toPowerHom (obsFamily F)).map,
    { respects := (respects_iff _).mp
        ((factors_obsCoverLocus _).mp (Subobject.factors_comp_arrow F))
      preserves := (ObservedPreorder.toPowerHom (obsFamily F)).preserves }⟩

/-- An observation map into the power is a family of maps respecting the covers. -/
def ofPowerObs (f : PowerObsMap X Γ E) : Γ ⟶ (obsCoverHomObject X E).carrier :=
  (obsCoverLocus X E).factorThru
    (ObservedPreorder.ofPowerHom (⟨f.val, f.property.preserves⟩ :
      obsBase X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ E)))
    (by
      rw [factors_obsCoverLocus, respects_iff, ObservedPreorder.toPowerHom_ofPowerHom]
      exact f.property.respects)

theorem powerAt_toPowerObs (F : Γ ⟶ (obsCoverHomObject X E).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.pres.base.carrier) :
    powerAt γ (x ≫ (toPowerObs F).val.arrow) = obsCoverValue X E (γ ≫ F) x := by
  refine (ObservedPreorder.powerAt_toPowerHom (obsFamily F) γ x).trans ?_
  simp only [ObservedPreorder.valueAt, obsFamily, obsCoverValue, obsCoverCode, Category.assoc]

theorem obsCoverValue_ofPowerObs (f : PowerObsMap X Γ E) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.pres.base.carrier) :
    obsCoverValue X E (γ ≫ ofPowerObs f) x = powerAt γ (x ≫ f.val.arrow) := by
  have h : ofPowerObs f ≫ obsCoverCode X E = ObservedPreorder.ofPowerHom (⟨f.val,
      f.property.preserves⟩ : obsBase X ⟶ ObservedDcpo.toObservedPreorder.obj
        (ObservedDcpo.powerObs Γ E)) ≫ ObservedPreorder.homCode _ _ := by
    rw [ofPowerObs, obsCoverCode, ← Category.assoc, Subobject.factorThru_arrow]
  rw [obsCoverValue, Category.assoc, h, ← Category.assoc]
  exact ObservedPreorder.valueAt_ofPowerHom (⟨f.val, f.property.preserves⟩ :
    obsBase X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ E)) γ x

@[simp] theorem ofPowerObs_toPowerObs (F : Γ ⟶ (obsCoverHomObject X E).carrier) :
    ofPowerObs (toPowerObs F) = F :=
  obsCoverHomObject_ext fun _ e x => by rw [obsCoverValue_ofPowerObs, powerAt_toPowerObs]

@[simp] theorem toPowerObs_ofPowerObs (f : PowerObsMap X Γ E) : toPowerObs (ofPowerObs f) = f :=
  Subtype.ext (OmegaFunctor.ext (power_ext fun _ e γ => by
    rw [powerAt_toPowerObs, obsCoverValue_ofPowerObs]))

/-- The correspondence preserves and reflects the pointwise order. -/
theorem toPowerObs_le_iff (F G : Γ ⟶ (obsCoverHomObject X E).carrier) :
    toPowerObs F ≤ toPowerObs G ↔ (obsCoverHomObject X E).relates F G := by
  refine (ObservedPreorder.toPowerHom_le_iff (obsFamily F) (obsFamily G)).trans ?_
  rw [ObservedPreorder.homObject_relates, obsCoverHomObject_relates]
  simp only [ObservedPreorder.valueAt, obsCoverValue, obsFamily, Category.assoc]

/-! ### The isomorphism -/

variable (X E)

private def obsRestrictArrow :
    (ObservedDcpo.homObject X.completion E).carrier ⟶ (obsCoverHomObject X E).carrier :=
  ofPowerObs (X.restrictIso (ObservedDcpo.powerObs _ E)
    (ObservedDcpo.toPowerHom (X := X.completion) (Y := E) (𝟙 _)))

variable {X E}

private theorem obsCoverValue_obsRestrictArrow
    (F : Γ ⟶ (ObservedDcpo.homObject X.completion E).carrier) (x : Γ ⟶ X.pres.base.carrier) :
    obsCoverValue X E (F ≫ obsRestrictArrow X E) x =
      ObservedDcpo.valueAt X.completion E F (x ≫ X.pres.unitHom.arrow) := by
  rw [obsRestrictArrow, obsCoverValue_ofPowerObs, restrictIso_apply, OmegaFunctor.arrow_comp,
    ← Category.assoc]
  exact (ObservedDcpo.powerAt_toPowerHom (𝟙 _) F (x ≫ X.pres.unitHom.arrow)).trans
    (by rw [Category.comp_id])

variable (X E)

/-- Restriction along `η_C` on the hom-objects of Theorem 16.3. -/
def obsRestrict : ObservedDcpo.homObject X.completion E ⟶ obsCoverHomObject X E :=
  OmegaFunctor.ofArrow (obsRestrictArrow X E) fun T F G h => (obsCoverHomObject_relates ..).mpr
    fun U e x => by
      rw [← Category.assoc, obsCoverValue_obsRestrictArrow, ← Category.assoc,
        obsCoverValue_obsRestrictArrow]
      exact (ObservedDcpo.homObject_relates ..).mp h e _

variable {X E}

/-- The restriction of a family of effective maps is its value on generators. -/
@[simp] theorem obsCoverValue_obsRestrict
    (F : Γ ⟶ (ObservedDcpo.homObject X.completion E).carrier) (x : Γ ⟶ X.pres.base.carrier) :
    obsCoverValue X E (F ≫ (obsRestrict X E).arrow) x =
      ObservedDcpo.valueAt X.completion E F (x ≫ X.pres.unitHom.arrow) :=
  obsCoverValue_obsRestrictArrow F x

theorem toPowerObs_obsRestrict (F : Γ ⟶ (ObservedDcpo.homObject X.completion E).carrier) :
    toPowerObs (F ≫ (obsRestrict X E).arrow) =
      X.restrictIso (ObservedDcpo.powerObs Γ E) (ObservedDcpo.toPowerHom F) :=
  Subtype.ext (OmegaFunctor.ext (power_ext fun T e γ => by
    rw [powerAt_toPowerObs, ← Category.assoc, obsCoverValue_obsRestrict, restrictIso_apply,
      OmegaFunctor.arrow_comp, ← Category.assoc e]
    exact (ObservedDcpo.powerAt_toPowerHom F γ (e ≫ X.pres.unitHom.arrow)).symm))

variable (X E)

private def obsExtendArrow :
    (obsCoverHomObject X E).carrier ⟶ (ObservedDcpo.homObject X.completion E).carrier :=
  ObservedDcpo.ofPowerHom ((X.restrictIso (ObservedDcpo.powerObs _ E)).symm
    (toPowerObs (X := X) (E := E) (𝟙 _)))

private theorem obsExtendArrow_restrict : obsExtendArrow X E ≫ (obsRestrict X E).arrow = 𝟙 _ :=
  obsCoverHomObject_ext fun T e x => by
    rw [Category.comp_id, ← Category.assoc, obsCoverValue_obsRestrict, obsExtendArrow,
      ObservedDcpo.valueAt_ofPowerHom, Category.assoc, ← OmegaFunctor.arrow_comp,
      ← restrictIso_apply, OrderIso.apply_symm_apply, powerAt_toPowerObs, Category.comp_id]

private theorem obsRestrict_reflects ⦃T : C⦄
    (F G : T ⟶ (ObservedDcpo.homObject X.completion E).carrier)
    (h : (obsCoverHomObject X E).relates (F ≫ (obsRestrict X E).arrow)
      (G ≫ (obsRestrict X E).arrow)) :
    (ObservedDcpo.homObject X.completion E).relates F G := by
  rw [← ObservedDcpo.toPowerHom_le_iff]
  apply (X.restrictIso (ObservedDcpo.powerObs T E)).le_iff_le.mp
  rw [← toPowerObs_obsRestrict, ← toPowerObs_obsRestrict]
  exact (toPowerObs_le_iff _ _).mpr h

/-- **Theorem 16.3 on hom-objects.** Restriction along `η_C` is an isomorphism of
Ω-categories between the effective maps `D_C(P) → E` and the monotone maps `f : P → E`
respecting the covers with `V f ∈ O_P` uniformly for `V ∈ O_E`. -/
def obsCoverHomIso : ObservedDcpo.homObject X.completion E ≅ obsCoverHomObject X E :=
  isoOfSection (obsRestrict X E) (ObservedDcpo.homObject_separated _ _) (obsExtendArrow X E)
    (obsExtendArrow_restrict X E) (obsRestrict_reflects X E)

@[simp] theorem obsCoverHomIso_hom : (obsCoverHomIso X E).hom = obsRestrict X E := rfl

/-! ### Naturality in the target -/

variable {X E} {E' : ObservedDcpo ρ σ}

/-- Postcomposition with an effective map preserves the observation property. -/
theorem IsObsMap.post {f : X.pres.base ⟶ E.dcpo.A} (hf : X.IsObsMap E f) (k : E ⟶ E') :
    X.IsObsMap E' (f ≫ k.map.f) where
  respects := CoverPresentation.respects_post hf.respects k.map
  preserves T V hV := by
    rw [Upper.comap_comp, ← Category.assoc]
    exact hf.preserves _ (k.preserves V hV)

variable (X) in
private def obsCoverPostArrow (k : E ⟶ E') :
    (obsCoverHomObject X E).carrier ⟶ (obsCoverHomObject X E').carrier :=
  ofPowerObs ⟨(toPowerObs (X := X) (E := E) (𝟙 _)).val ≫ (ObservedDcpo.powerObsMap _ k).map.f,
    (toPowerObs (𝟙 _)).property.post (ObservedDcpo.powerObsMap _ k)⟩

private theorem obsCoverValue_obsCoverPostArrow (k : E ⟶ E')
    (F : Γ ⟶ (obsCoverHomObject X E).carrier) (x : Γ ⟶ X.pres.base.carrier) :
    obsCoverValue X E' (F ≫ obsCoverPostArrow X k) x = obsCoverValue X E F x ≫ k.map.f.arrow := by
  rw [obsCoverPostArrow, obsCoverValue_ofPowerObs]
  change powerAt F (x ≫ (toPowerObs (𝟙 _)).val.arrow ≫ Code.post k.map.f.arrow) = _
  rw [← Category.assoc, powerAt_post, powerAt_toPowerObs, Category.comp_id]

variable (X) in
/-- Postcomposition with an effective map on the hom-objects of Theorem 16.3. -/
def obsCoverPost (k : E ⟶ E') : obsCoverHomObject X E ⟶ obsCoverHomObject X E' :=
  OmegaFunctor.ofArrow (obsCoverPostArrow X k) fun T F G h => (obsCoverHomObject_relates ..).mpr
    fun U e x => by
      rw [← Category.assoc, obsCoverValue_obsCoverPostArrow, ← Category.assoc,
        obsCoverValue_obsCoverPostArrow]
      exact k.map.f.map_rel ((obsCoverHomObject_relates ..).mp h e x)

@[simp] theorem obsCoverValue_obsCoverPost (k : E ⟶ E')
    (F : Γ ⟶ (obsCoverHomObject X E).carrier) (x : Γ ⟶ X.pres.base.carrier) :
    obsCoverValue X E' (F ≫ (obsCoverPost X k).arrow) x = obsCoverValue X E F x ≫ k.map.f.arrow :=
  obsCoverValue_obsCoverPostArrow k F x

/-- Naturality of Theorem 16.3 on hom-objects in the target. -/
theorem obsCoverHomIso_naturality (k : E ⟶ E') :
    ObservedDcpo.homPost X.completion k ≫ (obsCoverHomIso X E').hom =
      (obsCoverHomIso X E).hom ≫ obsCoverPost X k := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine obsCoverHomObject_ext fun T e x => ?_
  rw [← Category.assoc, obsCoverHomIso_hom, obsCoverValue_obsRestrict, ← Category.assoc,
    obsCoverValue_obsCoverPost, obsCoverHomIso_hom, obsCoverValue_obsRestrict]
  exact ObservedDcpo.valueAt_homPost k e (x ≫ X.pres.unitHom.arrow)

end ObservedPresentation

end EffectiveDomainTheory
