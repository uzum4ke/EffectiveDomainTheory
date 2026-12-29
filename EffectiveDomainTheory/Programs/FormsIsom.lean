import EffectiveDomainTheory.PartialFunctions.Slices.SliceClosed
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.FinCategory.Basic

/-!
# Isomorphism objects and automorphism groups in a slice (Proposition 38.10)

Fix an object `X` of a topos `𝒯` and work in the slice `𝒯/X`, which is cartesian closed
(`Slice.monoidalClosed`). For `A, B` over `X` and a stage `Z` over `X`, a **`Z`-parametrized
isomorphism** `A ≅ B` (`PIso Z A B`) is a pair of maps `A ×_X Z → B`, `B ×_X Z → A` that are
inverse in the parameter `Z`. It is an isomorphism `Z^*A ≅ Z^*B` over `Z`.

* **Proposition 38.10(ii)**: `Isom ρ A B` is built from pairs of inverse maps in the slice. It is
  the equalizer, inside `B^A ×_X A^B`, of the equations `vu = id` and `uv = id`. It represents
  parametrized isomorphisms (`isomEquiv`).
* **Proposition 38.10(i)**: `AutObj ρ C = Isom ρ C C` is `G = Aut_X(C)`, built inside the product
  `C^C ×_X C^C` of two endomorphism objects by `uv = vu = id`. Projection to either factor is
  monic and identifies `G` with the invertible endomorphisms (`autObj_fst_mono`,
  `factors_autObj_iff`). Composition and inversion give its internal group structure (`GrpObj`).
* **Proposition 38.10(iv)**: for a finite diagram `D : J ⥤ 𝒯/X`, `DIsom ρ D D'` is the
  equalizer inside `∏ⱼ Isom(D j, D' j)` of the conditions that the family commutes with every
  displayed arrow. `DAut ρ D = DIsom ρ D D` is the automorphism group of the whole diagram: the
  subgroup of the product of sort-automorphism groups that commutes with every displayed arrow,
  partial domains and interpretation maps included.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Forms

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite

variable {𝒯 : Type u} [Category.{v} 𝒯] [Regular 𝒯] {X : 𝒯}

/-- Maps out of a product are determined by their values at generalized elements. -/
theorem hom_ext_elem {A Z B : Over X} {u u' : A ⊗ Z ⟶ B}
    (h : ∀ {W : Over X} (a : W ⟶ A) (z : W ⟶ Z), lift a z ≫ u = lift a z ≫ u') :
    u = u' := by
  simpa only [lift_fst_snd, Category.id_comp] using h (fst A Z) (snd A Z)

/-! ## Parametrized isomorphisms -/

variable (Z A B) in
/-- A **`Z`-parametrized isomorphism** `A ≅ B` over `X`: an isomorphism `Z^*A ≅ Z^*B` over `Z`,
written as maps `A ×_X Z → B` and `B ×_X Z → A` that are inverse in the parameter `Z`. -/
structure PIso (Z A B : Over X) where
  /-- The forward map. -/
  hom : A ⊗ Z ⟶ B
  /-- The backward map. -/
  inv : B ⊗ Z ⟶ A
  hom_inv : lift hom (snd A Z) ≫ inv = fst A Z
  inv_hom : lift inv (snd B Z) ≫ hom = fst B Z

namespace PIso

variable {Z Z' Z'' A B D E : Over X}

attribute [reassoc (attr := simp)] hom_inv inv_hom

@[reassoc (attr := simp)]
theorem app_hom_inv (φ : PIso Z A B) {W : Over X} (a : W ⟶ A) (z : W ⟶ Z) :
    lift (lift a z ≫ φ.hom) z ≫ φ.inv = a := by
  have : lift (lift a z ≫ φ.hom) z = lift a z ≫ lift φ.hom (snd A Z) := by
    rw [comp_lift, lift_snd]
  rw [this, Category.assoc, hom_inv, lift_fst]

@[reassoc (attr := simp)]
theorem app_inv_hom (φ : PIso Z A B) {W : Over X} (b : W ⟶ B) (z : W ⟶ Z) :
    lift (lift b z ≫ φ.inv) z ≫ φ.hom = b := by
  have : lift (lift b z ≫ φ.inv) z = lift b z ≫ lift φ.inv (snd B Z) := by
    rw [comp_lift, lift_snd]
  rw [this, Category.assoc, inv_hom, lift_fst]

/-- The forward map determines a parametrized isomorphism. -/
@[ext]
theorem ext {φ ψ : PIso Z A B} (h : φ.hom = ψ.hom) : φ = ψ := by
  have hinv : φ.inv = ψ.inv := by
    apply hom_ext_elem
    intro W b z
    calc lift b z ≫ φ.inv
        = lift (lift (lift b z ≫ φ.inv) z ≫ ψ.hom) z ≫ ψ.inv := (app_hom_inv ψ _ z).symm
      _ = lift (lift (lift b z ≫ φ.inv) z ≫ φ.hom) z ≫ ψ.inv := by rw [h]
      _ = lift b z ≫ ψ.inv := by rw [app_inv_hom]
  cases φ; cases ψ
  dsimp only at h hinv
  subst h hinv
  rfl

/-- A parametrized map that is invertible in the parameter. -/
theorem hom_injective (φ : PIso Z A B) {W : Over X} (a a' : W ⟶ A) (z : W ⟶ Z)
    (h : lift a z ≫ φ.hom = lift a' z ≫ φ.hom) : a = a' := by
  rw [← app_hom_inv φ a z, h, app_hom_inv]

variable (Z A) in
/-- The identity. -/
@[simps]
def refl : PIso Z A A where
  hom := fst A Z
  inv := fst A Z
  hom_inv := lift_fst _ _
  inv_hom := lift_fst _ _

/-- Composition: first `φ`, then `ψ`. -/
@[simps]
def trans (φ : PIso Z A B) (ψ : PIso Z B D) : PIso Z A D where
  hom := lift φ.hom (snd A Z) ≫ ψ.hom
  inv := lift ψ.inv (snd D Z) ≫ φ.inv
  hom_inv := by simp only [comp_lift_assoc, lift_snd, app_hom_inv, hom_inv]
  inv_hom := by simp only [comp_lift_assoc, lift_snd, app_inv_hom, inv_hom]

/-- The inverse. -/
@[simps]
def symm (φ : PIso Z A B) : PIso Z B A where
  hom := φ.inv
  inv := φ.hom
  hom_inv := φ.inv_hom
  inv_hom := φ.hom_inv

/-- **Reindexing** along a map of parameters `h : Z' → Z`. -/
@[simps]
def reindex (h : Z' ⟶ Z) (φ : PIso Z A B) : PIso Z' A B where
  hom := A ◁ h ≫ φ.hom
  inv := B ◁ h ≫ φ.inv
  hom_inv := hom_ext_elem fun a z => by
    simp only [comp_lift_assoc, lift_whiskerLeft_assoc, lift_snd_assoc, app_hom_inv,
      lift_fst]
  inv_hom := hom_ext_elem fun a z => by
    simp only [comp_lift_assoc, lift_whiskerLeft_assoc, lift_snd_assoc, app_inv_hom,
      lift_fst]

variable (Z) in
/-- A global isomorphism, as a parametrized one. -/
@[simps]
def ofIso (e : A ≅ B) : PIso Z A B where
  hom := fst A Z ≫ e.hom
  inv := fst B Z ≫ e.inv
  hom_inv := by rw [lift_fst_assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  inv_hom := by rw [lift_fst_assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

@[simp]
theorem trans_assoc (φ : PIso Z A B) (ψ : PIso Z B D) (χ : PIso Z D E) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := by
  ext
  simp only [trans_hom, comp_lift_assoc, lift_snd]

@[simp]
theorem refl_trans (φ : PIso Z A B) : (refl Z A).trans φ = φ := by
  ext; simp only [trans_hom, refl_hom, lift_fst_snd, Category.id_comp]

@[simp]
theorem trans_refl (φ : PIso Z A B) : φ.trans (refl Z B) = φ := by
  ext; simp only [trans_hom, refl_hom, lift_fst]

@[simp]
theorem self_trans_symm (φ : PIso Z A B) : φ.trans φ.symm = refl Z A := by
  ext; simp only [trans_hom, symm_hom, hom_inv, refl_hom]

@[simp]
theorem symm_trans_self (φ : PIso Z A B) : φ.symm.trans φ = refl Z B := by
  ext; simp only [trans_hom, symm_hom, inv_hom, refl_hom]

@[simp]
theorem symm_symm (φ : PIso Z A B) : φ.symm.symm = φ := rfl

@[simp]
theorem reindex_id (φ : PIso Z A B) : φ.reindex (𝟙 Z) = φ := by
  ext; simp only [reindex_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]

theorem reindex_comp (h' : Z'' ⟶ Z') (h : Z' ⟶ Z) (φ : PIso Z A B) :
    φ.reindex (h' ≫ h) = (φ.reindex h).reindex h' := by
  ext; simp only [reindex_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]

@[simp]
theorem reindex_trans (h : Z' ⟶ Z) (φ : PIso Z A B) (ψ : PIso Z B D) :
    (φ.trans ψ).reindex h = (φ.reindex h).trans (ψ.reindex h) := by
  apply PIso.ext
  apply hom_ext_elem
  intro W a z
  simp only [reindex_hom, trans_hom, comp_lift_assoc, lift_whiskerLeft_assoc, lift_snd,
    lift_snd_assoc]

@[simp]
theorem reindex_symm (h : Z' ⟶ Z) (φ : PIso Z A B) : φ.symm.reindex h = (φ.reindex h).symm :=
  rfl

@[simp]
theorem reindex_refl (h : Z' ⟶ Z) : (refl Z A).reindex h = refl Z' A := by
  ext; simp only [reindex_hom, refl_hom, whiskerLeft_fst]

@[simp]
theorem reindex_ofIso (h : Z' ⟶ Z) (e : A ≅ B) : (ofIso Z e).reindex h = ofIso Z' e := by
  ext; simp only [reindex_hom, ofIso_hom, whiskerLeft_fst_assoc]

@[simp]
theorem ofIso_trans (e : A ≅ B) (e' : B ≅ D) :
    (ofIso Z e).trans (ofIso Z e') = ofIso Z (e ≪≫ e') := by
  ext; simp only [trans_hom, ofIso_hom, lift_fst_assoc, Iso.trans_hom, Category.assoc]

@[simp]
theorem ofIso_refl : ofIso Z (Iso.refl A) = refl Z A := by
  ext; simp only [ofIso_hom, Iso.refl_hom, Category.comp_id, refl_hom]

/-- Value of a composite at generalized elements. -/
@[reassoc (attr := simp)]
theorem app_trans_hom (φ : PIso Z A B) (ψ : PIso Z B D) {W : Over X} (a : W ⟶ A) (z : W ⟶ Z) :
    lift a z ≫ (φ.trans ψ).hom = lift (lift a z ≫ φ.hom) z ≫ ψ.hom := by
  simp only [trans_hom, comp_lift_assoc, lift_snd]

/-- **The group of parametrized automorphisms**: `g * h` is `g ∘ h`, first `h` then `g`. -/
instance : Group (PIso Z A A) where
  mul g h := h.trans g
  one := refl Z A
  inv := symm
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := self_trans_symm

theorem mul_def (g h : PIso Z A A) : g * h = h.trans g := rfl

theorem one_def : (1 : PIso Z A A) = refl Z A := rfl

theorem inv_def (g : PIso Z A A) : g⁻¹ = g.symm := rfl

variable (A) in
/-- Reindexing is a group homomorphism. -/
@[simps]
def reindexHom (h : Z' ⟶ Z) : PIso Z A A →* PIso Z' A A where
  toFun := reindex h
  map_one' := reindex_refl h
  map_mul' g g' := reindex_trans h g' g

end PIso

/-! ## Isomorphism objects -/

section Isom

variable [CartesianMonoidalCategory 𝒯] [MonoidalClosed 𝒯] {Ω : 𝒯}
variable (ρ : SubobjectRepresentableBy Ω)

/-- Currying in the slice. -/
abbrev curry {A B Z : Over X} (u : A ⊗ Z ⟶ B) : Z ⟶ Slice.Exp.obj ρ A B :=
  Slice.Exp.homEquiv ρ A Z B u

/-- Uncurrying in the slice. -/
abbrev uncurry {A B Z : Over X} (k : Z ⟶ Slice.Exp.obj ρ A B) : A ⊗ Z ⟶ B :=
  (Slice.Exp.homEquiv ρ A Z B).symm k

theorem curry_comp {A B Z Z' : Over X} (h : Z' ⟶ Z) (u : A ⊗ Z ⟶ B) :
    curry ρ (A ◁ h ≫ u) = h ≫ curry ρ u :=
  Slice.Exp.curry_natural h u

theorem uncurry_comp {A B Z Z' : Over X} (h : Z' ⟶ Z) (k : Z ⟶ Slice.Exp.obj ρ A B) :
    uncurry ρ (h ≫ k) = A ◁ h ≫ uncurry ρ k := by
  obtain ⟨u, rfl⟩ := (Slice.Exp.homEquiv ρ A Z B).surjective k
  rw [← curry_comp ρ h u]
  simp only [uncurry, curry, Equiv.symm_apply_apply]

theorem curry_injective {A B Z : Over X} {u u' : A ⊗ Z ⟶ B} (h : curry ρ u = curry ρ u') :
    u = u' :=
  (Slice.Exp.homEquiv ρ A Z B).injective h

variable (A B : Over X)

/-- The product `B^A ×_X A^B` of two exponentials. -/
abbrev Pairs : Over X := Slice.Exp.obj ρ A B ⊗ Slice.Exp.obj ρ B A

/-- The generic forward map on `B^A ×_X A^B`. -/
def homPart : A ⊗ Pairs ρ A B ⟶ B := uncurry ρ (fst _ _)

/-- The generic backward map on `B^A ×_X A^B`. -/
def invPart : B ⊗ Pairs ρ A B ⟶ A := uncurry ρ (snd _ _)

/-- The composites `vu` and `uv`, as a map to `A^A ×_X B^B`. -/
def composites : Pairs ρ A B ⟶ Slice.Exp.obj ρ A A ⊗ Slice.Exp.obj ρ B B :=
  lift (curry ρ (lift (homPart ρ A B) (snd _ _) ≫ invPart ρ A B))
    (curry ρ (lift (invPart ρ A B) (snd _ _) ≫ homPart ρ A B))

/-- The identities, as a map to `A^A ×_X B^B`. -/
def identities : Pairs ρ A B ⟶ Slice.Exp.obj ρ A A ⊗ Slice.Exp.obj ρ B B :=
  lift (curry ρ (fst _ _)) (curry ρ (fst _ _))

variable {A B}

theorem whisker_homPart {Z : Over X} (k : Z ⟶ Pairs ρ A B) :
    A ◁ k ≫ homPart ρ A B = uncurry ρ (k ≫ fst _ _) :=
  (uncurry_comp ρ k (fst _ _)).symm

theorem whisker_invPart {Z : Over X} (k : Z ⟶ Pairs ρ A B) :
    B ◁ k ≫ invPart ρ A B = uncurry ρ (k ≫ snd _ _) :=
  (uncurry_comp ρ k (snd _ _)).symm

/-- A pair `(u, v)` at stage `Z` satisfies `vu = id` and `uv = id`. -/
theorem pairs_eq_iff {Z : Over X} (k : Z ⟶ Pairs ρ A B) :
    k ≫ composites ρ A B = k ≫ identities ρ A B ↔
      lift (A ◁ k ≫ homPart ρ A B) (snd A Z) ≫ B ◁ k ≫ invPart ρ A B = fst A Z ∧
        lift (B ◁ k ≫ invPart ρ A B) (snd B Z) ≫ A ◁ k ≫ homPart ρ A B = fst B Z := by
  have e₁ : k ≫ composites ρ A B =
      lift (curry ρ (lift (A ◁ k ≫ homPart ρ A B) (snd A Z) ≫ B ◁ k ≫ invPart ρ A B))
        (curry ρ
          (lift (B ◁ k ≫ invPart ρ A B) (snd B Z) ≫ A ◁ k ≫ homPart ρ A B)) := by
    rw [composites, comp_lift, ← curry_comp, ← curry_comp]
    simp only [comp_lift_assoc, whiskerLeft_snd, lift_whiskerLeft_assoc]
  have e₂ : k ≫ identities ρ A B = lift (curry ρ (fst A Z)) (curry ρ (fst B Z)) := by
    rw [identities, comp_lift, ← curry_comp, ← curry_comp, whiskerLeft_fst, whiskerLeft_fst]
  rw [e₁, e₂]
  constructor
  · intro h
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [lift_fst, lift_snd] at h₁ h₂
    exact ⟨curry_injective ρ h₁, curry_injective ρ h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

variable (A B)

/-- **`Isom_X(A, B)`**, built from pairs of inverse maps in the slice: the equalizer of
`(vu, uv)` and `(id, id)` inside `B^A ×_X A^B`. -/
abbrev Isom : Over X := equalizer (composites ρ A B) (identities ρ A B)

/-- Its inclusion into `B^A ×_X A^B`. -/
abbrev Isom.ι : Isom ρ A B ⟶ Pairs ρ A B := equalizer.ι _ _

instance : Mono (Isom.ι ρ A B) := equalizer.ι_mono

/-- The generic parametrized isomorphism on `Isom_X(A, B)`. -/
@[simps]
def generic : PIso (Isom ρ A B) A B where
  hom := A ◁ Isom.ι ρ A B ≫ homPart ρ A B
  inv := B ◁ Isom.ι ρ A B ≫ invPart ρ A B
  hom_inv := ((pairs_eq_iff ρ _).mp (equalizer.condition _ _)).1
  inv_hom := ((pairs_eq_iff ρ _).mp (equalizer.condition _ _)).2

/-- **`Isom_X(A, B)` represents parametrized isomorphisms.** -/
def isomEquiv {Z : Over X} : (Z ⟶ Isom ρ A B) ≃ PIso Z A B where
  toFun k := (generic ρ A B).reindex k
  invFun φ := equalizer.lift (lift (curry ρ φ.hom) (curry ρ φ.inv)) (by
    rw [pairs_eq_iff, whisker_homPart, whisker_invPart, lift_fst, lift_snd]
    simp only [uncurry, curry, Equiv.symm_apply_apply]
    exact ⟨φ.hom_inv, φ.inv_hom⟩)
  left_inv k := by
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      change curry ρ (A ◁ k ≫ A ◁ Isom.ι ρ A B ≫ homPart ρ A B) =
        (k ≫ Isom.ι ρ A B) ≫ fst _ _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_homPart]
      exact (Slice.Exp.homEquiv ρ A Z B).apply_symm_apply _
    · rw [lift_snd]
      change curry ρ (B ◁ k ≫ B ◁ Isom.ι ρ A B ≫ invPart ρ A B) =
        (k ≫ Isom.ι ρ A B) ≫ snd _ _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_invPart]
      exact (Slice.Exp.homEquiv ρ B Z A).apply_symm_apply _
  right_inv φ := by
    apply PIso.ext
    change A ◁ (equalizer.lift _ _) ≫ A ◁ Isom.ι ρ A B ≫ homPart ρ A B = φ.hom
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Isom.ι, equalizer.lift_ι, whisker_homPart,
      lift_fst]
    exact (Slice.Exp.homEquiv ρ A Z B).symm_apply_apply _

variable {A B}

@[simp]
theorem isomEquiv_apply {Z : Over X} (k : Z ⟶ Isom ρ A B) :
    isomEquiv ρ A B k = (generic ρ A B).reindex k := rfl

theorem isomEquiv_comp {Z Z' : Over X} (h : Z' ⟶ Z) (k : Z ⟶ Isom ρ A B) :
    isomEquiv ρ A B (h ≫ k) = (isomEquiv ρ A B k).reindex h :=
  PIso.reindex_comp h k _

@[simp]
theorem isomEquiv_id : isomEquiv ρ A B (𝟙 _) = generic ρ A B := PIso.reindex_id _

theorem isomEquiv_symm_comp {Z Z' : Over X} (h : Z' ⟶ Z) (φ : PIso Z A B) :
    h ≫ (isomEquiv ρ A B).symm φ = (isomEquiv ρ A B).symm (φ.reindex h) := by
  apply (isomEquiv ρ A B).injective
  rw [isomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem isom_ext {Z : Over X} {k k' : Z ⟶ Isom ρ A B}
    (h : (isomEquiv ρ A B k).hom = (isomEquiv ρ A B k').hom) : k = k' :=
  (isomEquiv ρ A B).injective (PIso.ext h)

variable (A B) in
/-- **Evaluation** `Isom_X(A, B) ×_X A → B`. -/
def eval : Isom ρ A B ⊗ A ⟶ B := lift (snd _ _) (fst _ _) ≫ (generic ρ A B).hom

@[reassoc (attr := simp)]
theorem lift_eval {W Z : Over X} (z : W ⟶ Z) (φ : Z ⟶ Isom ρ A B) (a : W ⟶ A) :
    lift (z ≫ φ) a ≫ eval ρ A B = lift a z ≫ (isomEquiv ρ A B φ).hom := by
  simp only [eval, comp_lift_assoc, lift_snd, lift_fst, isomEquiv_apply, PIso.reindex_hom,
    lift_whiskerLeft_assoc]

theorem lift_eval' {W : Over X} (φ : W ⟶ Isom ρ A B) (a : W ⟶ A) :
    lift φ a ≫ eval ρ A B = lift a (𝟙 W) ≫ (isomEquiv ρ A B φ).hom := by
  simpa only [Category.id_comp] using lift_eval ρ (𝟙 W) φ a

/-- The evaluation of the inverse, `Isom_X(A, B) ×_X B → A`. -/
def evalInv : Isom ρ A B ⊗ B ⟶ A := lift (snd _ _) (fst _ _) ≫ (generic ρ A B).inv

@[reassoc (attr := simp)]
theorem lift_evalInv {W Z : Over X} (z : W ⟶ Z) (φ : Z ⟶ Isom ρ A B) (b : W ⟶ B) :
    lift (z ≫ φ) b ≫ evalInv ρ = lift b z ≫ (isomEquiv ρ A B φ).inv := by
  simp only [evalInv, comp_lift_assoc, lift_snd, lift_fst, isomEquiv_apply, PIso.reindex_inv,
    lift_whiskerLeft_assoc]

/-- After the cover by any family of isomorphisms, evaluation is an isomorphism:
`(t, a) ↦ (t, t(a))` has inverse `(t, b) ↦ (t, t⁻¹(b))`. -/
theorem isIso_lift_eval {Z : Over X} (h : Z ⟶ Isom ρ A B) :
    IsIso (lift (fst Z A) (lift (fst Z A ≫ h) (snd Z A) ≫ eval ρ A B)) := by
  rw [lift_eval]
  refine ⟨lift (fst Z B) (lift (snd Z B) (fst Z B) ≫ (isomEquiv ρ A B h).inv), ?_, ?_⟩ <;>
  apply CartesianMonoidalCategory.hom_ext <;>
  simp only [lift_fst, lift_snd, comp_lift_assoc, comp_lift, Category.id_comp,
    PIso.app_hom_inv, PIso.app_inv_hom]

/-! ## The automorphism group `G = Aut_X(C)` -/

variable (C : Over X)

/-- **`G = Aut_X(C)`**, constructed inside the product `C^C ×_X C^C` of two endomorphism objects
by the equations `uv = vu = id`. -/
abbrev AutObj : Over X := Isom ρ C C

/-- The presheaf of groups `Z ↦ Aut(Z^*C)` of parametrized automorphisms. -/
@[simps]
def autPresheaf : (Over X)ᵒᵖ ⥤ GrpCat.{v} where
  obj Z := GrpCat.of (PIso Z.unop C C)
  map h := GrpCat.ofHom (PIso.reindexHom C h.unop)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun φ => PIso.reindex_id φ)
  map_comp h h' := GrpCat.hom_ext (MonoidHom.ext fun φ => PIso.reindex_comp h'.unop h.unop φ)

/-- `Aut_X(C)` represents parametrized automorphisms. -/
def autRepresentableBy : (autPresheaf C ⋙ forget GrpCat).RepresentableBy (AutObj ρ C) where
  homEquiv := isomEquiv ρ C C
  homEquiv_comp h k := isomEquiv_comp ρ h k

/-- **The internal group structure of `Aut_X(C)`**: composition and inversion. -/
instance : GrpObj (AutObj ρ C) :=
  GrpObj.ofRepresentableBy _ (autPresheaf C) (autRepresentableBy ρ C)

open scoped MonObj

variable {C}

/-- Generalized elements of `Aut_X(C)` are parametrized automorphisms, as groups. -/
theorem isomEquiv_mul {Z : Over X} (g h : Z ⟶ AutObj ρ C) :
    isomEquiv ρ C C (g * h) = isomEquiv ρ C C g * isomEquiv ρ C C h :=
  ((yonedaGrpObjIsoOfRepresentableBy (AutObj ρ C) (autPresheaf C)
    (autRepresentableBy ρ C)).hom.app (op Z)).hom.map_mul g h

theorem isomEquiv_one {Z : Over X} : isomEquiv ρ C C (1 : Z ⟶ AutObj ρ C) = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy (AutObj ρ C) (autPresheaf C)
    (autRepresentableBy ρ C)).hom.app (op Z)).hom.map_one

theorem isomEquiv_inv {Z : Over X} (g : Z ⟶ AutObj ρ C) :
    isomEquiv ρ C C g⁻¹ = (isomEquiv ρ C C g)⁻¹ :=
  ((yonedaGrpObjIsoOfRepresentableBy (AutObj ρ C) (autPresheaf C)
    (autRepresentableBy ρ C)).hom.app (op Z)).hom.map_inv g

/-- The two projections of `Aut_X(C)` to the endomorphism object `C^C`. -/
def autFst : AutObj ρ C ⟶ Slice.Exp.obj ρ C C := Isom.ι ρ C C ≫ fst _ _

/-- The second projection, to the inverse. -/
def autSnd : AutObj ρ C ⟶ Slice.Exp.obj ρ C C := Isom.ι ρ C C ≫ snd _ _

theorem uncurry_autFst {Z : Over X} (g : Z ⟶ AutObj ρ C) :
    uncurry ρ (g ≫ autFst ρ) = (isomEquiv ρ C C g).hom := by
  rw [isomEquiv_apply, PIso.reindex_hom, generic_hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_homPart, autFst, Category.assoc]

theorem uncurry_autSnd {Z : Over X} (g : Z ⟶ AutObj ρ C) :
    uncurry ρ (g ≫ autSnd ρ) = (isomEquiv ρ C C g).inv := by
  rw [isomEquiv_apply, PIso.reindex_inv, generic_inv,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_invPart, autSnd, Category.assoc]

/-- **Projection to the first factor is monic**: an automorphism is determined by its forward
endomorphism. -/
instance autObj_fst_mono : Mono (autFst ρ (C := C)) where
  right_cancellation g g' h := by
    apply isom_ext ρ
    rw [← uncurry_autFst, ← uncurry_autFst, h]

/-- **Projection to the second factor is monic**. -/
instance autObj_snd_mono : Mono (autSnd ρ (C := C)) where
  right_cancellation g g' h := by
    apply (isomEquiv ρ C C).injective
    apply PIso.ext
    have : (isomEquiv ρ C C g).symm = (isomEquiv ρ C C g').symm := by
      apply PIso.ext
      rw [PIso.symm_hom, PIso.symm_hom, ← uncurry_autSnd, ← uncurry_autSnd, h]
    rw [← PIso.symm_symm (isomEquiv ρ C C g), this, PIso.symm_symm]

/-- **The first projection identifies `Aut_X(C)` with the invertible endomorphisms**: an
endomorphism at stage `Z` factors through it exactly when it has a parametrized inverse. -/
theorem factors_autObj_iff {Z : Over X} (u : Z ⟶ Slice.Exp.obj ρ C C) :
    (∃ g : Z ⟶ AutObj ρ C, g ≫ autFst ρ = u) ↔
      ∃ v : C ⊗ Z ⟶ C, lift (uncurry ρ u) (snd C Z) ≫ v = fst C Z ∧
        lift v (snd C Z) ≫ uncurry ρ u = fst C Z := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [uncurry_autFst]
    exact ⟨_, (isomEquiv ρ C C g).hom_inv, (isomEquiv ρ C C g).inv_hom⟩
  · rintro ⟨v, h₁, h₂⟩
    refine ⟨(isomEquiv ρ C C).symm ⟨uncurry ρ u, v, h₁, h₂⟩, ?_⟩
    apply (Slice.Exp.homEquiv ρ C Z C).symm.injective
    change uncurry ρ (_ ≫ autFst ρ) = uncurry ρ u
    rw [uncurry_autFst, Equiv.apply_symm_apply]

end Isom

/-! ## Isomorphisms of finite diagrams -/

section Diagram

variable {J : Type v} [SmallCategory J]

/-- The displayed arrows of a diagram shape. -/
abbrev Arr (J : Type v) [SmallCategory J] := Σ p : J × J, p.1 ⟶ p.2

variable {Z Z' Z'' : Over X} {D D' D'' : J ⥤ Over X}

variable (Z D D') in
/-- A **parametrized isomorphism of diagrams**: sortwise parametrized isomorphisms commuting with
every displayed arrow. -/
@[ext]
structure DPIso where
  /-- The sortwise isomorphisms. -/
  app : ∀ j, PIso Z (D.obj j) (D'.obj j)
  naturality : ∀ {i j : J} (f : i ⟶ j), D.map f ▷ Z ≫ (app j).hom = (app i).hom ≫ D'.map f

namespace DPIso

theorem naturality_inv (φ : DPIso Z D D') {i j : J} (f : i ⟶ j) :
    D'.map f ▷ Z ≫ (φ.app j).inv = (φ.app i).inv ≫ D.map f := by
  apply hom_ext_elem
  intro W b z
  apply (φ.app j).hom_injective _ _ z
  rw [lift_whiskerRight_assoc, PIso.app_inv_hom]
  conv_lhs => rw [← PIso.app_inv_hom (φ.app i) b z]
  rw [Category.assoc, ← φ.naturality f, lift_whiskerRight_assoc, Category.assoc]

/-- The value of a diagram isomorphism on a displayed arrow, at generalized elements. -/
@[reassoc]
theorem app_naturality (φ : DPIso Z D D') {i j : J} (f : i ⟶ j) {W : Over X}
    (a : W ⟶ D.obj i) (z : W ⟶ Z) :
    lift (a ≫ D.map f) z ≫ (φ.app j).hom = lift a z ≫ (φ.app i).hom ≫ D'.map f := by
  rw [← φ.naturality f, lift_whiskerRight_assoc]

variable (Z D) in
/-- The identity. -/
@[simps]
def refl : DPIso Z D D where
  app j := PIso.refl Z (D.obj j)
  naturality f := by simp only [PIso.refl_hom, whiskerRight_fst]

/-- Composition. -/
@[simps]
def trans (φ : DPIso Z D D') (ψ : DPIso Z D' D'') : DPIso Z D D'' where
  app j := (φ.app j).trans (ψ.app j)
  naturality f := by
    apply hom_ext_elem
    intro W a z
    rw [lift_whiskerRight_assoc, PIso.app_trans_hom, app_naturality, PIso.app_trans_hom_assoc,
      ← Category.assoc (lift a z) ((φ.app _).hom) (D'.map f), app_naturality]

/-- The inverse. -/
@[simps]
def symm (φ : DPIso Z D D') : DPIso Z D' D where
  app j := (φ.app j).symm
  naturality f := φ.naturality_inv f

/-- Reindexing. -/
@[simps]
def reindex (h : Z' ⟶ Z) (φ : DPIso Z D D') : DPIso Z' D D' where
  app j := (φ.app j).reindex h
  naturality f := by
    simp only [PIso.reindex_hom]
    rw [← whisker_exchange_assoc, φ.naturality, Category.assoc]

@[simp]
theorem trans_assoc (φ : DPIso Z D D') (ψ : DPIso Z D' D'') {D''' : J ⥤ Over X}
    (χ : DPIso Z D'' D''') : (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.trans_assoc _ _ _

@[simp]
theorem refl_trans (φ : DPIso Z D D') : (refl Z D).trans φ = φ := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.refl_trans _

@[simp]
theorem trans_refl (φ : DPIso Z D D') : φ.trans (refl Z D') = φ := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.trans_refl _

@[simp]
theorem self_trans_symm (φ : DPIso Z D D') : φ.trans φ.symm = refl Z D := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.self_trans_symm _

@[simp]
theorem symm_trans_self (φ : DPIso Z D D') : φ.symm.trans φ = refl Z D' := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.symm_trans_self _

@[simp]
theorem reindex_id (φ : DPIso Z D D') : φ.reindex (𝟙 Z) = φ := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.reindex_id _

theorem reindex_comp (h' : Z'' ⟶ Z') (h : Z' ⟶ Z) (φ : DPIso Z D D') :
    φ.reindex (h' ≫ h) = (φ.reindex h).reindex h' := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.reindex_comp _ _ _

@[simp]
theorem reindex_trans (h : Z' ⟶ Z) (φ : DPIso Z D D') (ψ : DPIso Z D' D'') :
    (φ.trans ψ).reindex h = (φ.reindex h).trans (ψ.reindex h) := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.reindex_trans _ _ _

@[simp]
theorem reindex_refl (h : Z' ⟶ Z) : (refl Z D).reindex h = refl Z' D := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.reindex_refl _

/-- A natural isomorphism of diagrams, as a parametrized one. -/
@[simps]
def ofIso (Z : Over X) (e : D ≅ D') : DPIso Z D D' where
  app j := PIso.ofIso Z (e.app j)
  naturality f := by
    simp only [PIso.ofIso_hom, Iso.app_hom, whiskerRight_fst_assoc, NatTrans.naturality,
      Category.assoc]

@[simp]
theorem reindex_ofIso (h : Z' ⟶ Z) (e : D ≅ D') : (ofIso Z e).reindex h = ofIso Z' e := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.reindex_ofIso _ _

@[simp]
theorem ofIso_trans (e : D ≅ D') (e' : D' ≅ D'') :
    (ofIso Z e).trans (ofIso Z e') = ofIso Z (e ≪≫ e') := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.ofIso_trans _ _

@[simp]
theorem ofIso_refl : ofIso Z (Iso.refl D) = refl Z D := by
  refine DPIso.ext (funext fun j => ?_); exact PIso.ofIso_refl

/-- The group of parametrized automorphisms of a diagram. -/
instance : Group (DPIso Z D D) where
  mul g h := h.trans g
  one := refl Z D
  inv := symm
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := self_trans_symm

theorem mul_def (g h : DPIso Z D D) : g * h = h.trans g := rfl

theorem one_def : (1 : DPIso Z D D) = refl Z D := rfl

theorem inv_def (g : DPIso Z D D) : g⁻¹ = g.symm := rfl

@[simp]
theorem mul_app (g h : DPIso Z D D) (j : J) : (g * h).app j = g.app j * h.app j := rfl

@[simp]
theorem one_app (j : J) : (1 : DPIso Z D D).app j = 1 := rfl

@[simp]
theorem inv_app (g : DPIso Z D D) (j : J) : g⁻¹.app j = (g.app j)⁻¹ := rfl

variable (D) in
/-- Reindexing is a group homomorphism. -/
@[simps]
def reindexHom (h : Z' ⟶ Z) : DPIso Z D D →* DPIso Z' D D where
  toFun := reindex h
  map_one' := reindex_refl h
  map_mul' g g' := reindex_trans h g' g

end DPIso

end Diagram

section DiagramIsom

variable {J : Type v} [SmallCategory J] [FinCategory J]
variable [CartesianMonoidalCategory 𝒯] [MonoidalClosed 𝒯] {Ω : 𝒯}
variable (ρ : SubobjectRepresentableBy Ω)
variable {Z Z' : Over X} (D D' : J ⥤ Over X)

/-- The product `∏ⱼ Isom_X(D j, D' j)` of the sortwise isomorphism objects. -/
abbrev SortIsoms : Over X := ∏ᶜ fun j => Isom ρ (D.obj j) (D'.obj j)

/-- The product of the exponentials indexed by the displayed arrows. -/
abbrev ArrowExps : Over X := ∏ᶜ fun a : Arr J => Slice.Exp.obj ρ (D.obj a.1.1) (D'.obj a.1.2)

/-- The `j`-th sort of the generic family on `∏ⱼ Isom_X(D j, D' j)`. -/
def sortPIso (j : J) : PIso (SortIsoms ρ D D') (D.obj j) (D'.obj j) :=
  isomEquiv ρ _ _ (Pi.π _ j)

/-- `a ↦ φ_j ∘ D a` on the displayed arrows `a : i → j`. -/
def natLeft : SortIsoms ρ D D' ⟶ ArrowExps ρ D D' :=
  Pi.lift fun a => curry ρ (D.map a.2 ▷ _ ≫ (sortPIso ρ D D' a.1.2).hom)

/-- `a ↦ D' a ∘ φ_i` on the displayed arrows `a : i → j`. -/
def natRight : SortIsoms ρ D D' ⟶ ArrowExps ρ D D' :=
  Pi.lift fun a => curry ρ ((sortPIso ρ D D' a.1.1).hom ≫ D'.map a.2)

/-- **The isomorphism object of two finite diagrams**: the equalizer, inside the product of the
sortwise isomorphism objects, of the conditions of commuting with every displayed arrow. -/
abbrev DIsom : Over X := equalizer (natLeft ρ D D') (natRight ρ D D')

/-- Its inclusion into the product of the sortwise isomorphism objects. -/
abbrev DIsom.ι : DIsom ρ D D' ⟶ SortIsoms ρ D D' := equalizer.ι _ _

instance : Mono (DIsom.ι ρ D D') := equalizer.ι_mono

/-- Its projection to the `j`-th sortwise isomorphism object. -/
def DIsom.proj (j : J) : DIsom ρ D D' ⟶ Isom ρ (D.obj j) (D'.obj j) :=
  DIsom.ι ρ D D' ≫ Pi.π _ j

variable {D D'}

theorem sortPIso_reindex {i : J} (k : Z ⟶ SortIsoms ρ D D') :
    (sortPIso ρ D D' i).reindex k = isomEquiv ρ _ _ (k ≫ Pi.π _ i) :=
  (isomEquiv_comp ρ k _).symm

theorem natural_iff (k : Z ⟶ SortIsoms ρ D D') :
    k ≫ natLeft ρ D D' = k ≫ natRight ρ D D' ↔
      ∀ {i j : J} (f : i ⟶ j), D.map f ▷ Z ≫ (isomEquiv ρ _ _ (k ≫ Pi.π _ j)).hom =
        (isomEquiv ρ _ _ (k ≫ Pi.π _ i)).hom ≫ D'.map f := by
  constructor
  · intro h i j f
    have := congrArg (· ≫ Pi.π _ (⟨(i, j), f⟩ : Arr J)) h
    simp only [natLeft, natRight, Category.assoc, Pi.lift_comp_π] at this
    rw [← curry_comp, ← curry_comp] at this
    have h' := curry_injective ρ this
    rw [← sortPIso_reindex, ← sortPIso_reindex, PIso.reindex_hom, PIso.reindex_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc]
    exact h'
  · intro h
    apply Pi.hom_ext
    rintro ⟨⟨i, j⟩, f⟩
    simp only [natLeft, natRight, Category.assoc, Pi.lift_comp_π]
    rw [← curry_comp, ← curry_comp]
    congr 1
    have := h f
    rw [← sortPIso_reindex, ← sortPIso_reindex, PIso.reindex_hom, PIso.reindex_hom,
      Category.assoc, ← whisker_exchange_assoc] at this
    exact this

variable (D D')

/-- The generic diagram isomorphism on `DIsom_X(D, D')`. -/
def dgeneric : DPIso (DIsom ρ D D') D D' where
  app j := isomEquiv ρ _ _ (DIsom.ι ρ D D' ≫ Pi.π _ j)
  naturality f := (natural_iff ρ (DIsom.ι ρ D D')).mp (equalizer.condition _ _) f

/-- **`DIsom_X(D, D')` represents parametrized isomorphisms of diagrams.** -/
def disomEquiv : (Z ⟶ DIsom ρ D D') ≃ DPIso Z D D' where
  toFun k := (dgeneric ρ D D').reindex k
  invFun φ := equalizer.lift (Pi.lift fun j => (isomEquiv ρ _ _).symm (φ.app j)) (by
    rw [natural_iff]
    intro i j f
    simp only [Pi.lift_comp_π, Equiv.apply_symm_apply]
    exact φ.naturality f)
  left_inv k := by
    apply equalizer.hom_ext
    apply Pi.hom_ext
    intro j
    rw [equalizer.lift_ι, Pi.lift_comp_π]
    apply (isomEquiv ρ _ _).injective
    rw [Equiv.apply_symm_apply]
    simp only [dgeneric, DPIso.reindex_app, DIsom.ι, Category.assoc, isomEquiv_comp]
  right_inv φ := by
    refine DPIso.ext (funext fun j => ?_)
    simp only [dgeneric, DPIso.reindex_app]
    rw [← isomEquiv_comp, DIsom.ι, equalizer.lift_ι_assoc, Pi.lift_comp_π,
      Equiv.apply_symm_apply]

variable {D D'}

@[simp]
theorem disomEquiv_apply (k : Z ⟶ DIsom ρ D D') :
    disomEquiv ρ D D' k = (dgeneric ρ D D').reindex k := rfl

theorem disomEquiv_comp (h : Z' ⟶ Z) (k : Z ⟶ DIsom ρ D D') :
    disomEquiv ρ D D' (h ≫ k) = (disomEquiv ρ D D' k).reindex h :=
  DPIso.reindex_comp h k _

@[simp]
theorem disomEquiv_id : disomEquiv ρ D D' (𝟙 _) = dgeneric ρ D D' := DPIso.reindex_id _

theorem disomEquiv_symm_comp (h : Z' ⟶ Z) (φ : DPIso Z D D') :
    h ≫ (disomEquiv ρ D D').symm φ = (disomEquiv ρ D D').symm (φ.reindex h) := by
  apply (disomEquiv ρ D D').injective
  rw [disomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The sortwise components of a diagram isomorphism. -/
theorem disomEquiv_app (k : Z ⟶ DIsom ρ D D') (j : J) :
    (disomEquiv ρ D D' k).app j = isomEquiv ρ _ _ (k ≫ DIsom.proj ρ D D' j) := by
  simp only [disomEquiv_apply, DPIso.reindex_app, dgeneric, DIsom.proj, isomEquiv_comp]

/-! ### The automorphism group of a diagram -/

variable (D)

/-- **The automorphism group of the whole diagram**: the subgroup of the product of the
sort-automorphism groups `∏ⱼ Aut_X(D j)` commuting with every displayed arrow. -/
abbrev DAut : Over X := DIsom ρ D D

/-- The presheaf of groups of parametrized automorphisms of the diagram. -/
@[simps]
def dautPresheaf : (Over X)ᵒᵖ ⥤ GrpCat.{v} where
  obj Z := GrpCat.of (DPIso Z.unop D D)
  map h := GrpCat.ofHom (DPIso.reindexHom D h.unop)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun φ => DPIso.reindex_id φ)
  map_comp h h' := GrpCat.hom_ext (MonoidHom.ext fun φ => DPIso.reindex_comp h'.unop h.unop φ)

/-- `DAut_X(D)` represents parametrized automorphisms of the diagram. -/
def dautRepresentableBy : (dautPresheaf D ⋙ forget GrpCat).RepresentableBy (DAut ρ D) where
  homEquiv := disomEquiv ρ D D
  homEquiv_comp h k := disomEquiv_comp ρ h k

/-- **The internal group structure of the automorphism group of the whole diagram.** -/
instance : GrpObj (DAut ρ D) :=
  GrpObj.ofRepresentableBy _ (dautPresheaf D) (dautRepresentableBy ρ D)

open scoped MonObj

variable {D}

theorem disomEquiv_mul (g h : Z ⟶ DAut ρ D) :
    disomEquiv ρ D D (g * h) = disomEquiv ρ D D g * disomEquiv ρ D D h :=
  ((yonedaGrpObjIsoOfRepresentableBy (DAut ρ D) (dautPresheaf D)
    (dautRepresentableBy ρ D)).hom.app (op Z)).hom.map_mul g h

theorem disomEquiv_one : disomEquiv ρ D D (1 : Z ⟶ DAut ρ D) = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy (DAut ρ D) (dautPresheaf D)
    (dautRepresentableBy ρ D)).hom.app (op Z)).hom.map_one

theorem disomEquiv_inv (g : Z ⟶ DAut ρ D) :
    disomEquiv ρ D D g⁻¹ = (disomEquiv ρ D D g)⁻¹ :=
  ((yonedaGrpObjIsoOfRepresentableBy (DAut ρ D) (dautPresheaf D)
    (dautRepresentableBy ρ D)).hom.app (op Z)).hom.map_inv g

/-- The projection to the `j`-th sort-automorphism group is a group homomorphism. -/
theorem proj_mul (g h : Z ⟶ DAut ρ D) (j : J) :
    (g * h) ≫ DIsom.proj ρ D D j =
      (g ≫ DIsom.proj ρ D D j) * (h ≫ DIsom.proj ρ D D j) := by
  apply (isomEquiv ρ _ _).injective
  rw [isomEquiv_mul, ← disomEquiv_app, ← disomEquiv_app, ← disomEquiv_app, disomEquiv_mul,
    DPIso.mul_app]

theorem proj_one (j : J) : (1 : Z ⟶ DAut ρ D) ≫ DIsom.proj ρ D D j = 1 := by
  apply (isomEquiv ρ _ _).injective
  rw [isomEquiv_one, ← disomEquiv_app, disomEquiv_one, DPIso.one_app]

theorem proj_inv (g : Z ⟶ DAut ρ D) (j : J) :
    g⁻¹ ≫ DIsom.proj ρ D D j = (g ≫ DIsom.proj ρ D D j)⁻¹ := by
  apply (isomEquiv ρ _ _).injective
  rw [isomEquiv_inv, ← disomEquiv_app, ← disomEquiv_app, disomEquiv_inv, DPIso.inv_app]

end DiagramIsom

end EffectiveDomainTheory.Forms
