import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Indexed categories and introspective theories (Construction 34.15)

Construction 34.15 uses the indexed terminology of [Ramesh, Chapter 2]:

* a `𝒯`-indexed category is a pseudofunctor `𝒯ᵒᵖ → Cat`, and an indexed functor is a
  pseudonatural transformation; an indexed lexcategory takes objects to categories with finite
  limits and arrows to functors preserving them (Ramesh, Definition 1.18; `IsIndexedLex`);
* the self-indexing `𝒯/−` sends `X` to `𝒯/X` and `u` to pullback `u*` (`selfIndexing`). More
  generally `selfIndexingAlong Φ` sends `X` to `𝒯/Φ X` and `u` to `(Φ u)*`. The comparison
  isomorphisms are the pullback comparisons, whose coherence holds because maps into a pullback
  are determined by their two projections (`pullbackIdIso`, `pullbackCompIso`, `pullbackCongr`);
* a natural transformation `p : Φ ⟶ Ψ` gives the indexed functor `X ↦ p_X*` from
  `selfIndexingAlong Ψ` to `selfIndexingAlong Φ` (`pullbackTrans`). The comparison square is the
  pullback comparison along the naturality square of `p`;
* **a pre-introspective theory** is a lexcategory `𝒯`, a `𝒯`-indexed lexcategory `C` and a lex
  indexed functor `F` from the self-indexing to `C` (Ramesh, Definition 2.1;
  `PreIntrospectiveTheory`);
* the indexed hom-presheaf of `A, B ∈ C(t)` sends `u : r → t` to `Hom_{C(r)}(u*A, u*B)`
  (Mathlib's `Pseudofunctor.presheafHom`). `C` is **locally representable** when these are all
  representable (Ramesh, Definition 1.19; `IsLocallyRepresentable`), and the theory is **locally
  introspective** when `C` is locally representable (Ramesh, Definition 2.8;
  `PreIntrospectiveTheory.IsLocallyIntrospective`);
* the global interpretation `S : 𝒯 → C(1)` and the name map `N_t : t → Hom_C(1, S t)` are the data
  of Ramesh, Theorem 2.5 (`PreIntrospectiveTheory.globalInterpretation`,
  `PreIntrospectiveTheory.nameElement`).

A displayed arrow `u*M → u*N` of `selfIndexingAlong Φ` is an arrow `M ×_{Φ S} Φ T → N` over
`Φ S` (`mapHomEquiv`), and the action of the indexed hom-presheaf is precomposition with the
comparison of pullbacks (`mapHomEquiv_presheafHom_map`). Hence a left adjoint `Φ ⊣ G` and
exponentials in the slices of `𝒯` represent the indexed homs of `selfIndexingAlong Φ` by
`X ×_{G Φ X} G(Bᴬ)`, along the unit (`representableBy`), as in the proof of Theorem 34.16 and
Ramesh, Theorem 1.20. A representation over every slice gives local representability
(`isLocallyRepresentable_of_isRepresentable`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w v'' v u v' u'

namespace EffectiveDomainTheory.Indexed

open CategoryTheory CategoryTheory.Limits Opposite Bicategory

variable {𝒯 : Type u} [Category.{v} 𝒯] [HasPullbacks 𝒯]

/-! ## Pullback comparisons with explicit components -/

section Pullbacks

/-- `(𝟙 X)* ≅ 𝟭`, by the first projection. -/
@[simps!]
def pullbackIdIso (X : 𝒯) : Over.pullback (𝟙 X) ≅ 𝟭 (Over X) :=
  NatIso.ofComponents (fun A => Over.isoMk
    { hom := pullback.fst A.hom (𝟙 X)
      inv := pullback.lift (𝟙 _) A.hom (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [pullback.condition] } (by simp [pullback.condition]))
    (fun f => by ext; simp)

/-- `f* g* ≅ (f g)*`, by the composite projections. -/
@[simps!]
def pullbackCompIso {X Y Z : 𝒯} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Over.pullback g ⋙ Over.pullback f ≅ Over.pullback (f ≫ g) :=
  NatIso.ofComponents (fun A => Over.isoMk
    { hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
        have h : pullback.fst ((Over.pullback g).obj A).hom f ≫ pullback.snd A.hom g =
            pullback.snd _ _ ≫ f := pullback.condition
        rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.assoc])
      inv := pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f) (by
          rw [pullback.condition, Category.assoc])) (pullback.snd _ _) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp
          · simp [pullback.condition]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp } (by simp))
    (fun h => by
      ext
      apply pullback.hom_ext <;> simp)

/-- `f* ≅ g*` for equal arrows, by the identity on both projections. -/
@[simps!]
def pullbackCongr {X Y : 𝒯} {f g : X ⟶ Y} (h : f = g) : Over.pullback f ≅ Over.pullback g :=
  NatIso.ofComponents (fun A => Over.isoMk
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [pullback.condition, h])
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [pullback.condition, h])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp } (by simp))
    (fun h => by
      ext
      apply pullback.hom_ext <;> simp)

theorem pullbackCongr_eq_eqToIso {X Y : 𝒯} {f g : X ⟶ Y} (h : f = g) :
    pullbackCongr h = eqToIso (by rw [h]) := by
  subst h
  ext A
  apply pullback.hom_ext <;> simp

@[reassoc]
theorem pullback_comp_id {X Y : 𝒯} (f : X ⟶ Y) :
    (pullbackCompIso f (𝟙 Y)).inv ≫ Functor.whiskerRight (pullbackIdIso Y).hom _ ≫
      (Functor.leftUnitor _).hom = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

@[reassoc]
theorem pullback_id_comp {X Y : 𝒯} (f : X ⟶ Y) :
    (pullbackCompIso (𝟙 X) f).inv ≫ Functor.whiskerLeft _ (pullbackIdIso X).hom ≫
      (Functor.rightUnitor _).hom = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

@[reassoc]
theorem pullback_assoc {X Y Z W : 𝒯} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (pullbackCompIso f (g ≫ h)).inv ≫ Functor.whiskerRight (pullbackCompIso g h).inv _ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (pullbackCompIso f g).hom ≫
        (pullbackCompIso (f ≫ g) h).hom = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

end Pullbacks

/-! ## The self-indexing -/

section SelfIndexing

variable {𝒰 : Type u'} [Category.{v'} 𝒰] (Φ : 𝒰 ⥤ 𝒯)

/-- The comparison `(Φ 𝟙)* ≅ 𝟭`. -/
abbrev alongId (X : 𝒰) : Over.pullback (Φ.map (𝟙 X)) ≅ 𝟭 _ :=
  pullbackCongr (Φ.map_id X) ≪≫ pullbackIdIso _

/-- The comparison `(Φ (y x))* ≅ (Φ x)* (Φ y)*`. -/
abbrev alongComp {A B C : 𝒰} (x : B ⟶ A) (y : C ⟶ B) :
    Over.pullback (Φ.map (y ≫ x)) ≅ Over.pullback (Φ.map x) ⋙ Over.pullback (Φ.map y) :=
  pullbackCongr (Φ.map_comp y x) ≪≫ (pullbackCompIso _ _).symm

theorem alongComp_assoc {A B C D : 𝒰} (x : B ⟶ A) (y : C ⟶ B) (z : D ⟶ C) :
    (alongComp Φ (y ≫ x) z).hom ≫ Functor.whiskerRight (alongComp Φ x y).hom _ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (alongComp Φ y z).inv ≫
        (alongComp Φ x (z ≫ y)).inv = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

theorem alongComp_id_left {A B : 𝒰} (x : B ⟶ A) :
    (alongComp Φ (𝟙 A) x).hom ≫ Functor.whiskerRight (alongId Φ A).hom _ ≫
      (Functor.leftUnitor _).hom = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

theorem alongComp_id_right {A B : 𝒰} (x : B ⟶ A) :
    (alongComp Φ x (𝟙 B)).hom ≫ Functor.whiskerLeft _ (alongId Φ B).hom ≫
      (Functor.rightUnitor _).hom = (pullbackCongr (by simp)).hom := by
  ext A
  apply pullback.hom_ext <;> simp

/-- The pseudofunctor `X ↦ 𝒯/Φ X`, `u ↦ (Φ u)*` with its pullback comparisons. -/
def selfIndexingAlongAux : Pseudofunctor (LocallyDiscrete 𝒰ᵒᵖ) Cat.{v, max u v} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Over (Φ.obj X.unop)))
    (fun f => (Over.pullback (Φ.map f.unop)).toCatHom)
    (fun X => Cat.Hom.isoMk (alongId Φ X.unop))
    (fun f g => Cat.Hom.isoMk (alongComp Φ f.unop g.unop))
    (fun f g h => by
      ext1
      simpa [pullbackCongr_eq_eqToIso] using! alongComp_assoc Φ f.unop g.unop h.unop)
    (fun f => by
      ext1
      simpa [pullbackCongr_eq_eqToIso] using! alongComp_id_left Φ f.unop)
    (fun f => by
      ext1
      simpa [pullbackCongr_eq_eqToIso] using! alongComp_id_right Φ f.unop)

/-- **The indexing along `Φ`**: `X ↦ 𝒯/Φ X` and `u ↦ (Φ u)*`. Its fibres and reindexing functors
are given literally, so that `(selfIndexingAlong Φ).obj X` is `𝒯/Φ X` at the transparency of
instances. -/
@[implicit_reducible]
def selfIndexingAlong : Pseudofunctor (LocallyDiscrete 𝒰ᵒᵖ) Cat.{v, max u v} where
  __ := selfIndexingAlongAux Φ
  obj X := Cat.of (Over (Φ.obj X.as.unop))
  map f := (Over.pullback (Φ.map f.as.unop)).toCatHom

@[simp] theorem selfIndexingAlong_obj (X : LocallyDiscrete 𝒰ᵒᵖ) :
    (selfIndexingAlong Φ).obj X = Cat.of (Over (Φ.obj X.as.unop)) := rfl

@[simp] theorem selfIndexingAlong_map {X Y : LocallyDiscrete 𝒰ᵒᵖ} (f : X ⟶ Y) :
    ((selfIndexingAlong Φ).map f).toFunctor = Over.pullback (Φ.map f.as.unop) := rfl

@[simp] theorem selfIndexingAlong_mapId (X : LocallyDiscrete 𝒰ᵒᵖ) :
    (selfIndexingAlong Φ).mapId X = Cat.Hom.isoMk (alongId Φ X.as.unop) := rfl

@[simp] theorem selfIndexingAlong_mapComp {X Y Z : LocallyDiscrete 𝒰ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (selfIndexingAlong Φ).mapComp f g = Cat.Hom.isoMk (alongComp Φ f.as.unop g.as.unop) := rfl

variable (𝒯) in
/-- **The self-indexing** `𝒯/−`: `X ↦ 𝒯/X` and `u ↦ u*`. -/
abbrev selfIndexing : Pseudofunctor (LocallyDiscrete 𝒯ᵒᵖ) Cat.{v, max u v} :=
  selfIndexingAlong (𝟭 𝒯)

/-! ## Pullback along a natural transformation -/

variable {Φ} {Ψ : 𝒰 ⥤ 𝒯} (α : Φ ⟶ Ψ)

/-- The comparison `(α_B)* (Ψ x)* ≅ (Φ x)* (α_A)*`, along the naturality square of `α`. -/
abbrev alongNat {A B : 𝒰} (x : B ⟶ A) :
    Over.pullback (Ψ.map x) ⋙ Over.pullback (α.app B) ≅
      Over.pullback (α.app A) ⋙ Over.pullback (Φ.map x) :=
  pullbackCompIso _ _ ≪≫ pullbackCongr (α.naturality x).symm ≪≫ (pullbackCompIso _ _).symm

theorem alongNat_id (A : 𝒰) :
    (alongNat α (𝟙 A)).hom ≫ Functor.whiskerLeft _ (alongId Φ A).hom =
      Functor.whiskerRight (alongId Ψ A).hom _ ≫ (Functor.leftUnitor _).hom ≫
        (Functor.rightUnitor _).inv := by
  ext B
  apply pullback.hom_ext <;> simp

theorem alongNat_comp {A B C : 𝒰} (x : B ⟶ A) (y : C ⟶ B) :
    (alongNat α (y ≫ x)).hom ≫ Functor.whiskerLeft _ (alongComp Φ x y).hom =
      Functor.whiskerRight (alongComp Ψ x y).hom _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (alongNat α y).hom ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (alongNat α x).hom _ ≫ (Functor.associator _ _ _).hom := by
  ext D
  repeat' apply pullback.hom_ext
  all_goals simp

/-- **The indexed functor `X ↦ α_X*`** from the indexing along `Ψ` to the indexing along `Φ`. -/
@[implicit_reducible]
def pullbackTrans : Pseudofunctor.StrongTrans (selfIndexingAlong Ψ) (selfIndexingAlong Φ) where
  app X := (Over.pullback (α.app X.as.unop)).toCatHom
  naturality f := Cat.Hom.isoMk (alongNat α f.as.unop)
  naturality_naturality := by
    intro X Y f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have h₁ : (selfIndexingAlong Ψ).map₂ η = 𝟙 _ := by
      rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id]
    have h₂ : (selfIndexingAlong Φ).map₂ η = 𝟙 _ := by
      rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id]
    rw [h₁, h₂]
    ext1
    exact (show Functor.whiskerRight (𝟙 (Over.pullback (Ψ.map f.as.unop)))
        (Over.pullback (α.app Y.as.unop)) ≫ (alongNat α f.as.unop).hom =
      (alongNat α f.as.unop).hom ≫ Functor.whiskerLeft (Over.pullback (α.app X.as.unop))
        (𝟙 (Over.pullback (Φ.map f.as.unop))) by simp)
  naturality_id X := by
    ext1
    exact alongNat_id α X.as.unop
  naturality_comp f g := by
    ext1
    exact alongNat_comp α f.as.unop g.as.unop

@[simp] theorem pullbackTrans_app (X : LocallyDiscrete 𝒰ᵒᵖ) :
    ((pullbackTrans α).app X).toFunctor = Over.pullback (α.app X.as.unop) := rfl

@[simp] theorem pullbackTrans_naturality {X Y : LocallyDiscrete 𝒰ᵒᵖ} (f : X ⟶ Y) :
    (pullbackTrans α).naturality f = Cat.Hom.isoMk (alongNat α f.as.unop) := rfl

/-- The comparison `(α_B)* (Ψ x)* ≅ (Φ x)* (α_A)*` keeps the underlying element. -/
@[reassoc]
theorem alongNat_hom_app_left_fst {A B : 𝒰} (x : B ⟶ A) (N : Over (Ψ.obj A)) :
    ((alongNat α x).hom.app N).left ≫
        pullback.fst ((Over.pullback (α.app A)).obj N).hom (Φ.map x) ≫
          pullback.fst N.hom (α.app A) =
      pullback.fst ((Over.pullback (Ψ.map x)).obj N).hom (α.app B) ≫
        pullback.fst N.hom (Ψ.map x) := by
  simp

end SelfIndexing

/-! ## The action on indexed homs -/

section Action

variable {𝒰 : Type u'} [Category.{v'} 𝒰] (Φ : 𝒰 ⥤ 𝒯)

open Pseudofunctor.LocallyDiscreteOpToCat

theorem selfIndexingAlong_mapComp'_hom_left {a b c : LocallyDiscrete 𝒰ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) (M : (selfIndexingAlong Φ).obj a) :
    (((selfIndexingAlong Φ).mapComp' f g fg h).hom.toNatTrans.app M).left =
      pullback.lift (f := pullback.snd M.hom (Φ.map f.as.unop)) (g := Φ.map g.as.unop)
        (pullback.lift (f := M.hom) (g := Φ.map f.as.unop) (pullback.fst _ _)
          (pullback.snd M.hom (Φ.map fg.as.unop) ≫ Φ.map g.as.unop) (by
            subst h
            simp [pullback.condition]))
        (pullback.snd M.hom (Φ.map fg.as.unop)) (by simp) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp
  · simp

theorem selfIndexingAlong_mapComp'_inv_left {a b c : LocallyDiscrete 𝒰ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) (M : (selfIndexingAlong Φ).obj a) :
    (((selfIndexingAlong Φ).mapComp' f g fg h).inv.toNatTrans.app M).left =
      pullback.lift (f := M.hom) (g := Φ.map fg.as.unop)
        (pullback.fst (pullback.snd M.hom (Φ.map f.as.unop)) (Φ.map g.as.unop) ≫
          pullback.fst M.hom (Φ.map f.as.unop))
        (pullback.snd (pullback.snd M.hom (Φ.map f.as.unop)) (Φ.map g.as.unop)) (by
          subst h
          simp [pullback.condition, pullback.condition_assoc]) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  apply pullback.hom_ext <;> simp [-Functor.map_comp]

/-- **Reindexing a displayed arrow**, at the first projection: the composite of the coherence
isomorphisms with `g*φ` is `φ` precomposed with the comparison of pullbacks. -/
theorem selfIndexingAlong_pull_left_fst {a₁ a₂ b c : LocallyDiscrete 𝒰ᵒᵖ} (f₁ : a₁ ⟶ b)
    (f₂ : a₂ ⟶ b) (g : b ⟶ c) (gf₁ : a₁ ⟶ c) (gf₂ : a₂ ⟶ c) (h₁ : f₁ ≫ g = gf₁)
    (h₂ : f₂ ≫ g = gf₂) {M₁ : (selfIndexingAlong Φ).obj a₁} {M₂ : (selfIndexingAlong Φ).obj a₂}
    (φ : ((selfIndexingAlong Φ).map f₁).toFunctor.obj M₁ ⟶
      ((selfIndexingAlong Φ).map f₂).toFunctor.obj M₂) :
    (((selfIndexingAlong Φ).mapComp' f₁ g gf₁ h₁).hom.toNatTrans.app M₁ ≫
        ((selfIndexingAlong Φ).map g).toFunctor.map φ ≫
          ((selfIndexingAlong Φ).mapComp' f₂ g gf₂ h₂).inv.toNatTrans.app M₂).left ≫
        pullback.fst M₂.hom (Φ.map gf₂.as.unop) =
      pullback.lift (f := M₁.hom) (g := Φ.map f₁.as.unop)
          (pullback.fst M₁.hom (Φ.map gf₁.as.unop))
          (pullback.snd M₁.hom (Φ.map gf₁.as.unop) ≫ Φ.map g.as.unop) (by
            subst h₁
            simp [pullback.condition]) ≫
        φ.left ≫ pullback.fst M₂.hom (Φ.map f₂.as.unop) := by
  subst h₁ h₂
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  simp
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- **Reindexing a displayed arrow** of the indexing along `Φ` by `pullHom` (the action of the
indexed hom-presheaf), at the first projection. -/
theorem selfIndexingAlong_pullHom_left_fst ⦃X₁ X₂ : 𝒰⦄ ⦃M₁ : (selfIndexingAlong Φ).obj ⟨op X₁⟩⦄
    ⦃M₂ : (selfIndexingAlong Φ).obj ⟨op X₂⟩⦄ ⦃Y : 𝒰⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((selfIndexingAlong Φ).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((selfIndexingAlong Φ).map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : 𝒰⦄ (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (pullHom φ g gf₁ gf₂ h₁ h₂).left ≫ pullback.fst M₂.hom (Φ.map gf₂.op.toLoc.as.unop) =
      pullback.lift (f := M₁.hom) (g := Φ.map f₁.op.toLoc.as.unop)
          (pullback.fst M₁.hom (Φ.map gf₁.op.toLoc.as.unop))
          (pullback.snd M₁.hom (Φ.map gf₁.op.toLoc.as.unop) ≫ Φ.map g.op.toLoc.as.unop) (by
            subst h₁
            exact (pullback.condition).trans (by simp)) ≫
        φ.left ≫ pullback.fst M₂.hom (Φ.map f₂.op.toLoc.as.unop) :=
  selfIndexingAlong_pull_left_fst Φ f₁.op.toLoc f₂.op.toLoc g.op.toLoc gf₁.op.toLoc gf₂.op.toLoc
    (by subst h₁; rfl) (by subst h₂; rfl) φ

/-- **Displayed arrows `u*M → u*N` are arrows `M ×_{Φ S} Φ T → N` over `Φ S`**, by the first
projection; the inverse pairs with the second projection. -/
def mapHomEquiv {a b : LocallyDiscrete 𝒰ᵒᵖ} (u : b ⟶ a) (M N : (selfIndexingAlong Φ).obj b) :
    (((selfIndexingAlong Φ).map u).toFunctor.obj M ⟶
        ((selfIndexingAlong Φ).map u).toFunctor.obj N) ≃
      ((Over.pullback M.hom ⋙ Over.map M.hom).obj (Over.mk (Φ.map u.as.unop)) ⟶ N) where
  toFun φ := Over.homMk ((pullbackSymmetry _ _).hom ≫ φ.left ≫
      pullback.fst N.hom (Φ.map u.as.unop)) (by
    have hφ : φ.left ≫ pullback.snd N.hom (Φ.map u.as.unop) =
        pullback.snd M.hom (Φ.map u.as.unop) := Over.w φ
    dsimp
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hφ,
      pullbackSymmetry_hom_comp_snd_assoc, pullback.condition])
  invFun ψ := Over.homMk (pullback.lift ((pullbackSymmetry _ _).inv ≫ ψ.left)
      (pullback.snd M.hom (Φ.map u.as.unop)) (by
    have hψ : ψ.left ≫ N.hom = pullback.snd (Φ.map u.as.unop) M.hom ≫ M.hom := Over.w ψ
    rw [Category.assoc, hψ, pullbackSymmetry_inv_comp_snd_assoc, pullback.condition])) (by
    dsimp
    exact pullback.lift_snd _ _ _)
  left_inv φ := by
    have hφ : φ.left ≫ pullback.snd N.hom (Φ.map u.as.unop) =
        pullback.snd M.hom (Φ.map u.as.unop) := Over.w φ
    apply Over.OverMorphism.ext
    dsimp
    apply pullback.hom_ext
    · simp
    · simp [hφ]
  right_inv ψ := by
    ext1
    simp

theorem mapHomEquiv_apply_left {a b : LocallyDiscrete 𝒰ᵒᵖ} (u : b ⟶ a)
    (M N : (selfIndexingAlong Φ).obj b)
    (φ : ((selfIndexingAlong Φ).map u).toFunctor.obj M ⟶
      ((selfIndexingAlong Φ).map u).toFunctor.obj N) :
    (mapHomEquiv Φ u M N φ).left =
      (pullbackSymmetry _ _).hom ≫ φ.left ≫ pullback.fst N.hom (Φ.map u.as.unop) := rfl

/-- **The action of the indexed hom-presheaf** of the indexing along `Φ` is precomposition with
the comparison of pullbacks. -/
theorem mapHomEquiv_presheafHom_map {S : 𝒰} (M N : (selfIndexingAlong Φ).obj ⟨op S⟩)
    {T₁ T₂ : Over S} (p : T₂ ⟶ T₁) (φ : ((selfIndexingAlong Φ).presheafHom M N).obj (op T₁)) :
    mapHomEquiv Φ T₂.hom.op.toLoc M N (((selfIndexingAlong Φ).presheafHom M N).map p.op φ) =
      (Over.pullback M.hom ⋙ Over.map M.hom).map
          (Over.homMk (Φ.map p.left) (by simp [← Φ.map_comp]) :
            Over.mk (Φ.map T₂.hom.op.toLoc.as.unop) ⟶ Over.mk (Φ.map T₁.hom.op.toLoc.as.unop)) ≫
        mapHomEquiv Φ T₁.hom.op.toLoc M N φ := by
  have e : ((selfIndexingAlong Φ).presheafHom M N).map p.op φ =
      pullHom φ p.left T₂.hom T₂.hom (Over.w p) (Over.w p) := rfl
  ext1
  rw [Over.comp_left, mapHomEquiv_apply_left, mapHomEquiv_apply_left, e,
    selfIndexingAlong_pullHom_left_fst]
  simp only [← Category.assoc]
  congr 2
  apply pullback.hom_ext
  · simp
  · simp

end Action

/-! ## Representability of the indexed homs -/

section Representability

variable {𝒰 : Type u'} [Category.{v} 𝒰] [HasPullbacks 𝒰] (Φ : 𝒰 ⥤ 𝒯) {G : 𝒯 ⥤ 𝒰}
  (adj : Φ ⊣ G)

/-- **Representability of the indexed homs** (Ramesh, Theorem 1.20, as in the proof of
Theorem 34.16(iii)): if `Φ ⊣ G` and `M ×_{Φ S} − ⊣ E` in `𝒯/Φ S`, the indexed hom-presheaf of
`M, N` over `S` is represented by `R_S(E N) = S ×_{G Φ S} G(E N)`, the pullback along the unit:
`Hom_{𝒰/S}(T, R_S(E N)) ≅ Hom_{𝒯/Φ S}(Φ T, E N) ≅ Hom_{𝒯/Φ S}(M ×_{Φ S} Φ T, N)
≅ Hom_{𝒯/Φ T}((Φ T)* M, (Φ T)* N)`. -/
def representableBy {S : 𝒰} (M N : (selfIndexingAlong Φ).obj ⟨op S⟩)
    {E : Over (Φ.obj S) ⥤ Over (Φ.obj S)} (expAdj : Over.pullback M.hom ⋙ Over.map M.hom ⊣ E) :
    ((selfIndexingAlong Φ).presheafHom M N).RepresentableBy
      ((Over.post G ⋙ Over.pullback (adj.unit.app S)).obj (E.obj N)) where
  homEquiv {T} := ((Over.postAdjunctionLeft adj).homEquiv T (E.obj N)).symm.trans
    ((expAdj.homEquiv _ N).symm.trans (mapHomEquiv Φ T.hom.op.toLoc M N).symm)
  homEquiv_comp {T₂ T₁} p g := by
    apply (mapHomEquiv Φ T₂.hom.op.toLoc M N).injective
    rw [mapHomEquiv_presheafHom_map]
    simp only [Equiv.trans_apply]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
    rfl

end Representability

/-! ## Introspective theories (Ramesh, Definitions 1.18, 1.19, 2.1 and 2.8, Theorem 2.5) -/

section Theories

variable {𝒰 : Type u'} [Category.{v'} 𝒰]

/-- **An indexed lexcategory** (Ramesh, Definition 1.18): the fibres have finite limits and the
reindexing functors preserve them. -/
class IsIndexedLex (C : Pseudofunctor (LocallyDiscrete 𝒰ᵒᵖ) Cat.{v, w}) : Prop where
  hasFiniteLimits (X : LocallyDiscrete 𝒰ᵒᵖ) : HasFiniteLimits (C.obj X)
  preservesFiniteLimits {X Y : LocallyDiscrete 𝒰ᵒᵖ} (f : X ⟶ Y) :
    PreservesFiniteLimits (C.map f).toFunctor

attribute [instance] IsIndexedLex.hasFiniteLimits IsIndexedLex.preservesFiniteLimits

/-- The indexing along `Φ` is an indexed lexcategory: slices have finite limits and pullback is a
right adjoint. -/
instance isIndexedLex_selfIndexingAlong {𝒮 : Type u} [Category.{v} 𝒮] [HasFiniteLimits 𝒮]
    (Φ : 𝒰 ⥤ 𝒮) : IsIndexedLex (selfIndexingAlong Φ) where
  hasFiniteLimits X := inferInstanceAs (HasFiniteLimits (Over (Φ.obj X.as.unop)))
  preservesFiniteLimits _ := inferInstanceAs (PreservesFiniteLimits (Over.pullback _))

/-- **Locally representable** (Ramesh, Definition 1.19): for `A, B ∈ C(t)` the `𝒰`-indexed set
`r ↦ {(m, n) | m : r → t, n : m*A → m*B}` is representable: it has a universal element `(π, ν)`,
so that every `(m, n)` is `(q π, q* ν)` for a unique `q : r → R`. -/
def IsLocallyRepresentable (C : Pseudofunctor (LocallyDiscrete 𝒰ᵒᵖ) Cat.{v'', w}) : Prop :=
  ∀ (t : 𝒰) (A B : C.obj ⟨op t⟩), ∃ (R : 𝒰) (π : R ⟶ t)
    (ν : (C.presheafHom A B).obj (op (Over.mk π))),
    ∀ (r : 𝒰) (m : r ⟶ t) (n : (C.presheafHom A B).obj (op (Over.mk m))),
      ∃! q : r ⟶ R, ∃ h : q ≫ π = m,
        (C.presheafHom A B).map (Over.homMk q h : Over.mk m ⟶ Over.mk π).op ν = n

/-- A representation of each indexed hom-presheaf over `𝒰/t` gives local representability: the
universal element is the image of the identity. -/
theorem isLocallyRepresentable_of_isRepresentable {𝒮 : Type u} [Category.{v} 𝒮]
    {C : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, w}}
    (h : ∀ (t : 𝒮) (A B : C.obj ⟨op t⟩), (C.presheafHom A B).IsRepresentable) :
    IsLocallyRepresentable C := by
  intro t A B
  obtain ⟨R, ⟨e⟩⟩ := (h t A B).has_representation
  have key : ∀ (r : 𝒮) (m : r ⟶ t) (q : r ⟶ R.left) (hq : q ≫ R.hom = m),
      (C.presheafHom A B).map (Over.homMk q hq : Over.mk m ⟶ Over.mk R.hom).op
        (e.homEquiv (𝟙 R)) = e.homEquiv (Over.homMk q hq) := by
    intro r m q hq
    rw [← e.homEquiv_comp]
    erw [Category.comp_id]
  refine ⟨R.left, R.hom, e.homEquiv (𝟙 R), fun r m n => ⟨(e.homEquiv.symm n).left,
    ⟨Over.w _, (key r m _ (Over.w _)).trans (e.homEquiv.apply_symm_apply n)⟩, ?_⟩⟩
  rintro q ⟨hq, rfl⟩
  exact (congrArg CommaMorphism.left
      (e.homEquiv.symm_apply_apply (Over.homMk q hq : Over.mk m ⟶ R))).symm.trans
    (congrArg (fun x => (e.homEquiv.symm x).left) (key r _ q hq).symm)

variable {𝒯' : Type u} [Category.{v} 𝒯'] [HasFiniteLimits 𝒯']

variable (𝒯') in
/-- **A pre-introspective theory** (Ramesh, Definition 2.1): a lexcategory `𝒯`, a `𝒯`-indexed
lexcategory `C` and an indexed functor `F : 𝒯/− → C` whose components preserve finite limits. -/
structure PreIntrospectiveTheory where
  /-- The indexed lexcategory `C`. -/
  C : Pseudofunctor (LocallyDiscrete 𝒯'ᵒᵖ) Cat.{v, max u v}
  [isIndexedLex : IsIndexedLex C]
  /-- The indexed functor `F : 𝒯/− → C`. -/
  F : Pseudofunctor.StrongTrans (selfIndexing 𝒯') C
  /-- Its components are lexfunctors. -/
  preservesFiniteLimits (X : LocallyDiscrete 𝒯'ᵒᵖ) : PreservesFiniteLimits (F.app X).toFunctor

namespace PreIntrospectiveTheory

attribute [instance] isIndexedLex preservesFiniteLimits

variable (𝔗 : PreIntrospectiveTheory 𝒯')

/-- **Locally introspective** (Ramesh, Definition 2.8): the indexed lexcategory is locally
representable. -/
def IsLocallyIntrospective : Prop := IsLocallyRepresentable 𝔗.C

/-- The global sections `Glob(C) = C(1)`. -/
abbrev Glob : Type _ := 𝔗.C.obj ⟨op (⊤_ 𝒯')⟩

/-- **The global interpretation** `S : 𝒯 → Glob(C)`, `S t = F₁(t → 1)` (Ramesh, Theorem 2.5). -/
@[implicit_reducible]
def globalInterpretation : 𝒯' ⥤ 𝔗.Glob :=
  (Over.equivalenceOfIsTerminal terminalIsTerminal).inverse ⋙ (𝔗.F.app ⟨op (⊤_ 𝒯')⟩).toFunctor

/-- `F_t` sends the terminal object `t → t` of `𝒯/t` to a terminal object. -/
def appTerminal (t : 𝒯') : IsTerminal ((𝔗.F.app ⟨op t⟩).toFunctor.obj (Over.mk (𝟙 t))) :=
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (𝔗.F.app ⟨op t⟩).toFunctor :=
    (𝔗.preservesFiniteLimits ⟨op t⟩).preservesFiniteLimits _
  Over.mkIdTerminal.isTerminalObj (𝔗.F.app ⟨op t⟩).toFunctor

/-- The generic element `⟨id, id⟩ : (t → t) → !_t*(t → 1)` of the self-indexing at `t`. -/
def genericSection (t : 𝒯') : Over.mk (𝟙 t) ⟶ ((selfIndexing 𝒯').map
    (terminal.from t).op.toLoc).toFunctor.obj
      ((Over.equivalenceOfIsTerminal terminalIsTerminal).inverse.obj t) :=
  Over.homMk (pullback.lift (𝟙 t) (𝟙 t) (terminal.hom_ext _ _)) (by simp)

/-- **The name element** `N_t(id_t) ∈ Hom_{C(t)}(1, S t)` (Ramesh, Theorem 2.5), for a terminal
object `1` of `Glob(C)`: `F_t` applied to the generic element, after the comparison of the terminal
objects `!_t* 1 ≅ F_t(t → t)` and followed by the comparison `F_t !_t* ≅ !_t* F₁`. By Yoneda it
determines the natural `N_t : t → Hom_C(1, S t)`. -/
def nameElement (one : 𝔗.Glob) (t : 𝒯') :
    (𝔗.C.presheafHom one (𝔗.globalInterpretation.obj t)).obj
      (op (Over.mk (terminal.from t))) :=
  (𝔗.appTerminal t).from _ ≫ (𝔗.F.app ⟨op t⟩).toFunctor.map (genericSection t) ≫
    (𝔗.F.naturality (terminal.from t).op.toLoc).hom.toNatTrans.app
      ((Over.equivalenceOfIsTerminal terminalIsTerminal).inverse.obj t)

/-- **The name map** `t → □t` induced by a representation `□t` of the indexed global elements
`Hom_C(1, S t)`. -/
def nameMap {one : 𝔗.Glob} {t : 𝒯'} {B : Over (⊤_ 𝒯')}
    (R : (𝔗.C.presheafHom one (𝔗.globalInterpretation.obj t)).RepresentableBy B) :
    t ⟶ B.left :=
  (R.homEquiv.symm (𝔗.nameElement one t)).left

/-! ### The theory of pullbacks along a natural transformation -/

variable {Φ : 𝒯' ⥤ 𝒯'} (α : Φ ⟶ 𝟭 𝒯')

/-- **The pre-introspective theory of `α : Φ → id`**: `C(X) = 𝒯/Φ X`, `u^{C*} = (Φ u)*` and
`F_X = α_X* : 𝒯/X → C(X)`. -/
abbrev ofPullback : PreIntrospectiveTheory 𝒯' where
  C := selfIndexingAlong Φ
  F := pullbackTrans α
  preservesFiniteLimits _ := inferInstanceAs (PreservesFiniteLimits (Over.pullback _))

/-- The name element of `t` reads off `α_t`: its underlying element is the second projection
followed by `α_t`. -/
theorem ofPullback_nameElement_fst (one : (ofPullback α).Glob) (t : 𝒯') :
    ((ofPullback α).nameElement one t).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ α.app t := by
  set τ := ((ofPullback α).appTerminal t).from
    (((ofPullback α).C.map (terminal.from t).op.toLoc).toFunctor.obj one)
  have hτ : τ.left ≫ pullback.snd (𝟙 t) (α.app t) = pullback.snd _ _ := Over.w τ
  have key : τ.left ≫ pullback.fst (𝟙 t) (α.app t) = pullback.snd _ _ ≫ α.app t := by
    rw [← hτ, Category.assoc, ← pullback.condition, Category.comp_id]
  simp only [nameElement, genericSection, globalInterpretation]
  simp
  exact key

/-- The displayed arrow `1 ×_{Φ 1} Φ t → S t` corresponding to the name element of `t` is `α_t`
on the underlying elements. -/
theorem ofPullback_mapHomEquiv_nameElement_fst (one : (ofPullback α).Glob) (t : 𝒯') :
    (mapHomEquiv Φ (Over.mk (terminal.from t)).hom.op.toLoc one
        ((ofPullback α).globalInterpretation.obj t) ((ofPullback α).nameElement one t)).left ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ α.app t := by
  rw [mapHomEquiv_apply_left]
  simp only [Category.assoc]
  rw [ofPullback_nameElement_fst, pullbackSymmetry_hom_comp_snd_assoc]
  rfl

end PreIntrospectiveTheory

end Theories

end EffectiveDomainTheory.Indexed
