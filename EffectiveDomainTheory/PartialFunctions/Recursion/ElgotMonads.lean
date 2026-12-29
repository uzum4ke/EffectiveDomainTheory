import EffectiveDomainTheory.PartialFunctions.Recursion.ConwayOperators
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Complete Elgot monads and the coproduct trace (§34.4 and §34.5)

The external categorical definitions used by Theorems 34.11 and 34.13.

* `CompleteElgotMonad T`: an operation `f ↦ f‡` from `X → T(Y + X)` to `X → T Y` satisfying the
  fixed-point law (34.5), naturality (34.6), the codiagonal law (34.7) and uniformity (34.8).
* `CompleteElgotMonad.dinatural`: dinaturality follows from the fixed-point law, the codiagonal
  law and uniformity.
* `ChosenCoproducts`: a choice of finite coproducts, its symmetric monoidal structure
  (`ChosenCoproducts.monoidal`, `ChosenCoproducts.symmetric`) and the cartesian structure of the
  opposite category (`ChosenCoproducts.cartesianOp`).
* `IterationOperator`: the iteration operators dual to Conway operators. By the Conway–trace
  correspondence they determine a trace for the coproduct (`IterationOperator.trace`), with
  `Tr^U(f) = [id, (f ι_U)‡] f ι_X` (`IterationOperator.trace_eq`).
* `kleisliCoproducts T`: the coproducts of the Kleisli category are those of the base, with the
  injections followed by the unit. A complete Elgot monad gives an iteration operator on its
  Kleisli category (`CompleteElgotMonad.iteration`), hence the trace (34.9)
  (`CompleteElgotMonad.kleisliTrace`, `CompleteElgotMonad.kleisliTrace_of`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## Kleisli extension -/

section Extension

variable {D : Type u} [Category.{v} D] (T : Monad D) {X Y Z : D}

/-- Kleisli extension `g⋆ : T X → T Y` of `g : X → T Y`. -/
abbrev kleisliExt (g : X ⟶ T.obj Y) : T.obj X ⟶ T.obj Y := T.map g ≫ T.μ.app Y

@[reassoc]
theorem unit_kleisliExt (g : X ⟶ T.obj Y) : T.η.app X ≫ kleisliExt T g = g := by
  have h := T.η.naturality g
  simp only [Functor.id_map, Functor.id_obj] at h
  rw [kleisliExt, ← Category.assoc, ← h, Category.assoc, T.left_unit, Category.comp_id]

theorem kleisliExt_unit : kleisliExt T (T.η.app X) = 𝟙 (T.obj X) := T.right_unit X

@[reassoc]
theorem kleisliExt_comp (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
    kleisliExt T f ≫ kleisliExt T g = kleisliExt T (f ≫ kleisliExt T g) := by
  have h := T.μ.naturality g
  simp only [Functor.comp_map] at h
  simp only [kleisliExt, Category.assoc, T.map_comp]
  rw [← reassoc_of% h, T.assoc]

@[reassoc]
theorem map_kleisliExt (r : X ⟶ Y) (g : Y ⟶ T.obj Z) :
    T.map r ≫ kleisliExt T g = kleisliExt T (r ≫ g) := by
  rw [kleisliExt, kleisliExt, T.map_comp, Category.assoc]

theorem map_eq_kleisliExt (r : X ⟶ Y) : T.map r = kleisliExt T (r ≫ T.η.app Y) := by
  rw [← map_kleisliExt, kleisliExt_unit, Category.comp_id]

@[reassoc]
theorem kleisliExt_map (f : X ⟶ T.obj Y) (r : Y ⟶ Z) :
    kleisliExt T f ≫ T.map r = kleisliExt T (f ≫ T.map r) := by
  rw [map_eq_kleisliExt, kleisliExt_comp]

end Extension

/-! ## Complete Elgot monads -/

/-- A complete Elgot monad: iteration for all equation morphisms `X → T(Y + X)`, satisfying the
fixed-point law, naturality, the codiagonal law and uniformity. -/
structure CompleteElgotMonad {D : Type u} [Category.{v} D] [HasBinaryCoproducts D]
    (T : Monad D) where
  /-- `f ↦ f‡`. -/
  iterate : ∀ {X Y : D}, (X ⟶ T.obj (Y ⨿ X)) → (X ⟶ T.obj Y)
  /-- (34.5): `f‡ = [η, f‡]⋆ f`. -/
  fixpoint : ∀ {X Y : D} (f : X ⟶ T.obj (Y ⨿ X)),
    f ≫ kleisliExt T (coprod.desc (T.η.app Y) (iterate f)) = iterate f
  /-- (34.6): `g⋆ f‡ = ((g ⊕ η)⋆ f)‡`. -/
  naturality : ∀ {X Y Z : D} (f : X ⟶ T.obj (Y ⨿ X)) (g : Y ⟶ T.obj Z),
    iterate f ≫ kleisliExt T g =
      iterate (f ≫ kleisliExt T (coprod.desc (g ≫ T.map coprod.inl)
        (coprod.inr ≫ T.η.app (Z ⨿ X))))
  /-- (34.7): `(h‡)‡ = (T[id, ι_X] h)‡`. -/
  codiagonal : ∀ {X Y : D} (h : X ⟶ T.obj ((Y ⨿ X) ⨿ X)),
    iterate (iterate h) = iterate (h ≫ T.map (coprod.desc (𝟙 (Y ⨿ X)) coprod.inr))
  /-- (34.8): if `f u = T(id + u) k` then `f‡ u = k‡`. -/
  uniformity : ∀ {X Y Z : D} (r : Z ⟶ X) (f : X ⟶ T.obj (Y ⨿ X)) (k : Z ⟶ T.obj (Y ⨿ Z)),
    r ≫ f = k ≫ T.map (coprod.map (𝟙 Y) r) → r ≫ iterate f = iterate k

namespace CompleteElgotMonad

variable {D : Type u} [Category.{v} D] [HasBinaryCoproducts D] {T : Monad D}
variable (E : CompleteElgotMonad T) {X Y Z S : D}

/-- The system `x ↦ f x`, `z ↦ g z` of two mutually recursive equations, on a coproduct `S` of the
two state objects: its solution at the first component eliminates the second one. -/
theorem iterate_system {a : X ⟶ S} {b : Z ⟶ S} (hS : IsColimit (BinaryCofan.mk a b))
    (f : X ⟶ T.obj (Y ⨿ Z)) (g : Z ⟶ T.obj (Y ⨿ X)) {h : S ⟶ T.obj (Y ⨿ S)}
    (ha : a ≫ h = f ≫ T.map (coprod.map (𝟙 Y) b)) (hb : b ≫ h = g ≫ T.map (coprod.map (𝟙 Y) a)) :
    a ≫ E.iterate h =
      E.iterate (f ≫ kleisliExt T (coprod.desc (coprod.inl ≫ T.η.app (Y ⨿ X)) g)) := by
  -- count a transition to `Z` as inner, and a transition to `X` as outer
  obtain ⟨w, wa, wb⟩ : ∃ w : S ⟶ T.obj ((Y ⨿ S) ⨿ S),
      a ≫ w = f ≫ T.map (coprod.desc (coprod.inl ≫ coprod.inl) (b ≫ coprod.inr)) ∧
      b ≫ w = g ≫ T.map (coprod.desc (coprod.inl ≫ coprod.inl)
        (a ≫ coprod.inr ≫ coprod.inl)) := by
    obtain ⟨w, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hS
      (f ≫ T.map (coprod.desc (coprod.inl ≫ coprod.inl) (b ≫ coprod.inr)))
      (g ≫ T.map (coprod.desc (coprod.inl ≫ coprod.inl) (a ≫ coprod.inr ≫ coprod.inl)))
    exact ⟨w, h₁, h₂⟩
  have hw : w ≫ T.map (coprod.desc (𝟙 (Y ⨿ S)) coprod.inr) = h := by
    refine BinaryCofan.IsColimit.hom_ext hS ?_ ?_
    · change a ≫ _ = a ≫ _
      rw [← Category.assoc, wa, ha, Category.assoc, ← T.map_comp]
      congr 2
      ext <;> simp
    · change b ≫ _ = b ≫ _
      rw [← Category.assoc, wb, hb, Category.assoc, ← T.map_comp]
      congr 2
      ext <;> simp
  have ib : b ≫ E.iterate w = g ≫ T.map (coprod.map (𝟙 Y) a) := by
    rw [← E.fixpoint w, ← Category.assoc, wb, Category.assoc, map_kleisliExt, map_eq_kleisliExt]
    congr 2
    ext <;> simp
  have ia : a ≫ E.iterate w =
      (f ≫ kleisliExt T (coprod.desc (coprod.inl ≫ T.η.app (Y ⨿ X)) g)) ≫
        T.map (coprod.map (𝟙 Y) a) := by
    rw [← E.fixpoint w, ← Category.assoc, wa, Category.assoc, map_kleisliExt, Category.assoc,
      kleisliExt_map]
    congr 2
    apply coprod.hom_ext
    · have k := T.η.naturality (coprod.map (𝟙 Y) a)
      simp only [Functor.id_map] at k
      simp only [coprod.desc_comp, coprod.inl_desc, Category.assoc]
      rw [← k]
      simp
    · simp only [coprod.desc_comp, coprod.inr_desc, Category.assoc]
      exact ib
  rw [← hw, ← E.codiagonal w]
  exact E.uniformity a _ _ ia

/-- **Dinaturality** of iteration. -/
theorem dinatural (f : X ⟶ T.obj (Y ⨿ Z)) (g : Z ⟶ T.obj (Y ⨿ X)) :
    E.iterate (f ≫ kleisliExt T (coprod.desc (coprod.inl ≫ T.η.app (Y ⨿ X)) g)) =
      f ≫ kleisliExt T (coprod.desc (T.η.app Y)
        (E.iterate (g ≫ kleisliExt T (coprod.desc (coprod.inl ≫ T.η.app (Y ⨿ Z)) f)))) := by
  let h : X ⨿ Z ⟶ T.obj (Y ⨿ (X ⨿ Z)) :=
    coprod.desc (f ≫ T.map (coprod.map (𝟙 Y) coprod.inr))
      (g ≫ T.map (coprod.map (𝟙 Y) coprod.inl))
  have ha : coprod.inl ≫ h = f ≫ T.map (coprod.map (𝟙 Y) coprod.inr) := coprod.inl_desc _ _
  have hb : coprod.inr ≫ h = g ≫ T.map (coprod.map (𝟙 Y) coprod.inl) := coprod.inr_desc _ _
  have hS : IsColimit (BinaryCofan.mk (coprod.inl : X ⟶ X ⨿ Z) coprod.inr) := coprodIsCoprod X Z
  rw [← E.iterate_system hS f g ha hb,
    ← E.iterate_system (BinaryCofan.isColimitFlip hS) g f hb ha]
  calc coprod.inl ≫ E.iterate h
      = coprod.inl ≫ h ≫ kleisliExt T (coprod.desc (T.η.app Y) (E.iterate h)) := by
        rw [E.fixpoint]
    _ = f ≫ kleisliExt T (coprod.desc (T.η.app Y) (coprod.inr ≫ E.iterate h)) := by
        rw [← Category.assoc, ha, Category.assoc, map_kleisliExt]
        congr 2
        ext <;> simp

end CompleteElgotMonad

/-! ## Chosen finite coproducts -/

/-- A choice of finite coproducts in a category. -/
structure ChosenCoproducts (K : Type u) [Category.{v} K] where
  /-- The coproduct `X + Y`. -/
  sum : K → K → K
  /-- The left injection. -/
  inl : ∀ X Y : K, X ⟶ sum X Y
  /-- The right injection. -/
  inr : ∀ X Y : K, Y ⟶ sum X Y
  /-- The copairing `[f, g]`. -/
  desc : ∀ {X Y Z : K}, (X ⟶ Z) → (Y ⟶ Z) → (sum X Y ⟶ Z)
  inl_desc : ∀ {X Y Z : K} (f : X ⟶ Z) (g : Y ⟶ Z), inl X Y ≫ desc f g = f
  inr_desc : ∀ {X Y Z : K} (f : X ⟶ Z) (g : Y ⟶ Z), inr X Y ≫ desc f g = g
  hom_ext : ∀ {X Y Z : K} {a b : sum X Y ⟶ Z}, inl X Y ≫ a = inl X Y ≫ b →
    inr X Y ≫ a = inr X Y ≫ b → a = b
  /-- The initial object. -/
  zero : K
  /-- The arrows out of the initial object. -/
  fromZero : ∀ X : K, zero ⟶ X
  zero_ext : ∀ {X : K} (a b : zero ⟶ X), a = b

namespace ChosenCoproducts

variable {K : Type u} [Category.{v} K] (S : ChosenCoproducts K) {X Y Z W : K}

attribute [reassoc (attr := simp)] inl_desc inr_desc

theorem desc_comp (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    S.desc f g ≫ h = S.desc (f ≫ h) (g ≫ h) :=
  S.hom_ext (by simp) (by simp)

theorem desc_inl_inr : S.desc (S.inl X Y) (S.inr X Y) = 𝟙 (S.sum X Y) :=
  S.hom_ext (by simp) (by simp)

/-- `(X + Y) + Z ≅ X + (Y + Z)`. -/
@[simps]
def assocIso (X Y Z : K) : S.sum (S.sum X Y) Z ≅ S.sum X (S.sum Y Z) where
  hom := S.desc (S.desc (S.inl X _) (S.inl Y Z ≫ S.inr X _)) (S.inr Y Z ≫ S.inr X _)
  inv := S.desc (S.inl X Y ≫ S.inl _ Z) (S.desc (S.inr X Y ≫ S.inl _ Z) (S.inr _ Z))
  hom_inv_id := S.hom_ext (S.hom_ext (by simp) (by simp)) (by simp)
  inv_hom_id := S.hom_ext (by simp) (S.hom_ext (by simp) (by simp))

/-- `0 + X ≅ X`. -/
@[simps]
def leftIso (X : K) : S.sum S.zero X ≅ X where
  hom := S.desc (S.fromZero X) (𝟙 X)
  inv := S.inr _ _
  hom_inv_id := S.hom_ext (S.zero_ext _ _) (by simp)
  inv_hom_id := by simp

/-- `X + 0 ≅ X`. -/
@[simps]
def rightIso (X : K) : S.sum X S.zero ≅ X where
  hom := S.desc (𝟙 X) (S.fromZero X)
  inv := S.inl _ _
  hom_inv_id := S.hom_ext (by simp) (S.zero_ext _ _)
  inv_hom_id := by simp

/-- `X + Y ≅ Y + X`. -/
@[simps]
def swapIso (X Y : K) : S.sum X Y ≅ S.sum Y X where
  hom := S.desc (S.inr _ _) (S.inl _ _)
  inv := S.desc (S.inr _ _) (S.inl _ _)
  hom_inv_id := S.hom_ext (by simp) (by simp)
  inv_hom_id := S.hom_ext (by simp) (by simp)

/-- The action `f + g` of the coproduct on arrows. -/
def map {X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') : S.sum X Y ⟶ S.sum X' Y' :=
  S.desc (f ≫ S.inl _ _) (g ≫ S.inr _ _)

@[reassoc (attr := simp)]
theorem inl_map {X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.inl X Y ≫ S.map f g = f ≫ S.inl _ _ := S.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_map {X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.inr X Y ≫ S.map f g = g ≫ S.inr _ _ := S.inr_desc _ _

/-! The coherence equations, on the injections. -/

theorem map_id_id (X Y : K) : S.map (𝟙 X) (𝟙 Y) = 𝟙 (S.sum X Y) :=
  S.hom_ext (by simp) (by simp)

theorem map_map {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : K} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁)
    (g₂ : Y₂ ⟶ Z₂) : S.map f₁ f₂ ≫ S.map g₁ g₂ = S.map (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  S.hom_ext (by simp) (by simp)

theorem assoc_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : K} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    S.map (S.map f₁ f₂) f₃ ≫ (S.assocIso Y₁ Y₂ Y₃).hom =
      (S.assocIso X₁ X₂ X₃).hom ≫ S.map f₁ (S.map f₂ f₃) :=
  S.hom_ext (S.hom_ext (by simp) (by simp)) (by simp)

theorem left_natural (f : X ⟶ Y) :
    S.map (𝟙 S.zero) f ≫ (S.leftIso Y).hom = (S.leftIso X).hom ≫ f :=
  S.hom_ext (S.zero_ext _ _) (by simp)

theorem right_natural (f : X ⟶ Y) :
    S.map f (𝟙 S.zero) ≫ (S.rightIso Y).hom = (S.rightIso X).hom ≫ f :=
  S.hom_ext (by simp) (S.zero_ext _ _)

theorem pentagon (W X Y Z : K) :
    S.map (S.assocIso W X Y).hom (𝟙 Z) ≫ (S.assocIso W (S.sum X Y) Z).hom ≫
        S.map (𝟙 W) (S.assocIso X Y Z).hom =
      (S.assocIso (S.sum W X) Y Z).hom ≫ (S.assocIso W X (S.sum Y Z)).hom :=
  S.hom_ext (S.hom_ext (S.hom_ext (by simp) (by simp)) (by simp)) (by simp)

theorem triangle (X Y : K) : (S.assocIso X S.zero Y).hom ≫ S.map (𝟙 X) (S.leftIso Y).hom =
    S.map (S.rightIso X).hom (𝟙 Y) :=
  S.hom_ext (S.hom_ext (by simp) (S.zero_ext _ _)) (by simp)

theorem swap_natural {X' Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.map f g ≫ (S.swapIso X' Y').hom = (S.swapIso X Y).hom ≫ S.map g f :=
  S.hom_ext (by simp) (by simp)

theorem hexagon (X Y Z : K) :
    (S.assocIso X Y Z).hom ≫ (S.swapIso X (S.sum Y Z)).hom ≫ (S.assocIso Y Z X).hom =
      S.map (S.swapIso X Y).hom (𝟙 Z) ≫ (S.assocIso Y X Z).hom ≫
        S.map (𝟙 Y) (S.swapIso X Z).hom :=
  S.hom_ext (S.hom_ext (by simp) (by simp)) (by simp)

theorem hexagon' (X Y Z : K) :
    (S.assocIso X Y Z).inv ≫ (S.swapIso (S.sum X Y) Z).hom ≫ (S.assocIso Z X Y).inv =
      S.map (𝟙 X) (S.swapIso Y Z).hom ≫ (S.assocIso X Z Y).inv ≫
        S.map (S.swapIso X Z).hom (𝟙 Y) :=
  S.hom_ext (by simp) (S.hom_ext (by simp) (by simp))

/-- The monoidal structure `(+, 0)`. -/
@[implicit_reducible]
def monoidal : MonoidalCategory K :=
  letI : MonoidalCategoryStruct K := {
    tensorObj := S.sum
    whiskerLeft := fun X _ _ g => S.map (𝟙 X) g
    whiskerRight := fun f Y => S.map f (𝟙 Y)
    tensorHom := fun f g => S.map f g
    tensorUnit := S.zero
    associator := S.assocIso
    leftUnitor := S.leftIso
    rightUnitor := S.rightIso }
  .ofTensorHom
    (id_tensorHom_id := S.map_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := S.map_map)
    (associator_naturality := S.assoc_natural)
    (leftUnitor_naturality := S.left_natural)
    (rightUnitor_naturality := S.right_natural)
    (pentagon := S.pentagon)
    (triangle := S.triangle)

section Monoidal

open MonoidalCategory

/-- The coproduct is symmetric. -/
@[implicit_reducible]
def symmetric : letI := S.monoidal; SymmetricCategory K :=
  letI := S.monoidal
  { braiding := S.swapIso
    braiding_naturality_right := fun X _ _ g => S.swap_natural (𝟙 X) g
    braiding_naturality_left := fun f Z => S.swap_natural f (𝟙 Z)
    hexagon_forward := S.hexagon
    hexagon_reverse := S.hexagon'
    symmetry := fun X Y => (S.swapIso X Y).hom_inv_id }

theorem inl_def (X Y : K) : S.inl X S.zero ≫ S.map (𝟙 X) (S.fromZero Y) = S.inl X Y := by simp

theorem inr_def (X Y : K) : S.inr S.zero Y ≫ S.map (S.fromZero X) (𝟙 Y) = S.inr X Y := by simp

/-- The opposite category is cartesian, with the opposite of the monoidal structure `(+, 0)`. -/
@[implicit_reducible]
def cartesianOp : CartesianMonoidalCategory Kᵒᵖ :=
  letI := S.monoidal
  { (inferInstance : MonoidalCategory Kᵒᵖ) with
    isTerminalTensorUnit := IsTerminal.ofUniqueHom (fun X => (S.fromZero X.unop).op)
      fun _ _ => Quiver.Hom.unop_inj (S.zero_ext _ _)
    fst := fun X Y => (S.inl X.unop Y.unop).op
    snd := fun X Y => (S.inr X.unop Y.unop).op
    fst_def := fun X Y => Quiver.Hom.unop_inj (by
      exact (S.inl_def X.unop Y.unop).symm)
    snd_def := fun X Y => Quiver.Hom.unop_inj (by
      exact (S.inr_def X.unop Y.unop).symm)
    tensorProductIsBinaryProduct := fun X Y => BinaryFan.IsLimit.mk _
      (fun f g => (S.desc f.unop g.unop).op)
      (fun f g => Quiver.Hom.unop_inj (S.inl_desc f.unop g.unop))
      (fun f g => Quiver.Hom.unop_inj (S.inr_desc f.unop g.unop))
      (fun f g m h₁ h₂ => Quiver.Hom.unop_inj (S.hom_ext
        ((congrArg Quiver.Hom.unop h₁).trans (S.inl_desc f.unop g.unop).symm)
        ((congrArg Quiver.Hom.unop h₂).trans (S.inr_desc f.unop g.unop).symm))) }

end Monoidal

end ChosenCoproducts

/-! ## Traces on opposite categories -/

section OppositeTrace

open MonoidalCategory

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [SymmetricCategory K]

/-- The opposite of a symmetric monoidal category is symmetric. -/
@[implicit_reducible]
def symmetricOp : SymmetricCategory Kᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (by
    change (β_ X.unop Y.unop).hom ≫ (β_ Y.unop X.unop).hom = _
    rw [SymmetricCategory.symmetry]
    rfl)

/-- A trace on the opposite category is a trace. -/
def SymmetricTrace.unop (t : letI := symmetricOp (K := K); SymmetricTrace Kᵒᵖ) :
    SymmetricTrace K :=
  letI := symmetricOp (K := K)
  { trace := fun U f => (t.trace (op U) f.op).unop
    tighten_left := fun g f => congrArg Quiver.Hom.unop (t.tighten_right f.op g.op)
    tighten_right := fun f h => congrArg Quiver.Hom.unop (t.tighten_left h.op f.op)
    sliding := fun f g => (congrArg Quiver.Hom.unop (t.sliding f.op g.op)).symm
    vanishing_unit := fun {X Y} f => (congrArg Quiver.Hom.unop (t.vanishing_unit f.op)).trans (by
      change ((ρ_ X).inv ≫ f) ≫ (ρ_ Y).hom = _
      rw [Category.assoc])
    vanishing_tensor := fun {X Y U V} f => by
      have h := congrArg Quiver.Hom.unop (t.vanishing_tensor (X := op Y) (Y := op X)
        (U := op U) (V := op V) f.op)
      refine Eq.trans ?_ h
      refine congrArg (fun k => (t.trace (op (U ⊗ V)) k).unop) ?_
      change ((α_ X U V).inv ≫ f ≫ (α_ Y U V).hom).op =
        ((((α_ X U V).inv ≫ f) ≫ (α_ Y U V).hom)).op
      rw [Category.assoc]
    superposing := fun {X Y U} Z f => by
      have h := congrArg Quiver.Hom.unop (t.superposing (X := op Y) (Y := op X) (U := op U)
        (op Z) f.op)
      refine Eq.trans ?_ h
      refine congrArg (fun k => (t.trace (op U) k).unop) ?_
      change ((α_ Z X U).hom ≫ Z ◁ f ≫ (α_ Z Y U).inv).op =
        ((((α_ Z X U).hom ≫ Z ◁ f) ≫ (α_ Z Y U).inv)).op
      rw [Category.assoc]
    yanking := fun U => congrArg Quiver.Hom.unop (t.yanking (op U)) }

end OppositeTrace

/-! ## Iteration operators -/

/-- An iteration operator for chosen finite coproducts, the dual of a Conway operator. -/
structure IterationOperator {K : Type u} [Category.{v} K] (S : ChosenCoproducts K) where
  /-- `f ↦ f‡`. -/
  iterate : ∀ {X Y : K}, (X ⟶ S.sum Y X) → (X ⟶ Y)
  /-- The fixed-point equation. -/
  fixpoint : ∀ {X Y : K} (f : X ⟶ S.sum Y X), f ≫ S.desc (𝟙 Y) (iterate f) = iterate f
  /-- Naturality. -/
  naturality : ∀ {X Y Z : K} (f : X ⟶ S.sum Y X) (g : Y ⟶ Z),
    iterate (f ≫ S.desc (g ≫ S.inl Z X) (S.inr Z X)) = iterate f ≫ g
  /-- Dinaturality. -/
  dinatural : ∀ {X Y Z : K} (f : X ⟶ S.sum Y Z) (g : Z ⟶ S.sum Y X),
    iterate (f ≫ S.desc (S.inl Y X) g) =
      f ≫ S.desc (𝟙 Y) (iterate (g ≫ S.desc (S.inl Y Z) f))
  /-- The codiagonal equation. -/
  codiagonal : ∀ {X Y : K} (h : X ⟶ S.sum (S.sum Y X) X),
    iterate (iterate h) = iterate (h ≫ S.desc (𝟙 (S.sum Y X)) (S.inr Y X))

namespace IterationOperator

open MonoidalCategory

variable {K : Type u} [Category.{v} K] {S : ChosenCoproducts K} (I : IterationOperator S)
variable {X Y U : K}

theorem naturality_map {X Y Z : K} (f : X ⟶ S.sum Y X) (g : Y ⟶ Z) :
    I.iterate (f ≫ S.map g (𝟙 X)) = I.iterate f ≫ g := by
  rw [← I.naturality, ChosenCoproducts.map, Category.id_comp]

/-- Pairing in the opposite category is copairing. -/
theorem lift_op {A B Z : Kᵒᵖ} (f : Z ⟶ A) (g : Z ⟶ B) : letI := S.cartesianOp
    CartesianMonoidalCategory.lift f g = (S.desc f.unop g.unop).op := by
  let := S.cartesianOp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.lift_fst]
    exact Quiver.Hom.unop_inj (S.inl_desc f.unop g.unop).symm
  · rw [CartesianMonoidalCategory.lift_snd]
    exact Quiver.Hom.unop_inj (S.inr_desc f.unop g.unop).symm

/-- An iteration operator is a Conway operator on the opposite category. -/
def conway : letI := S.cartesianOp; ConwayOperator Kᵒᵖ :=
  letI := S.cartesianOp
  { dagger := fun {X A} F => (I.iterate (X := A.unop) (Y := X.unop) F.unop).op
    fixed := fun {X A} F => by
      rw [lift_op]
      exact Quiver.Hom.unop_inj (I.fixpoint (X := A.unop) (Y := X.unop) F.unop)
    param := fun {X Y A} h F => Quiver.Hom.unop_inj
      (I.naturality_map (X := A.unop) (Y := X.unop) (Z := Y.unop) F.unop h.unop)
    dinatural := fun {X A B} f g => by
      rw [lift_op, lift_op, lift_op]
      exact Quiver.Hom.unop_inj
        (I.dinatural (X := A.unop) (Y := X.unop) (Z := B.unop) g.unop f.unop)
    diagonal := fun {X A} h => by
      rw [lift_op]
      exact Quiver.Hom.unop_inj (I.codiagonal (X := A.unop) (Y := X.unop) h.unop) }

/-- **The coproduct trace of an iteration operator**, by the Conway–trace correspondence in the
opposite category. -/
def trace : letI := S.monoidal; letI := S.symmetric; SymmetricTrace K :=
  letI := S.monoidal
  letI := S.symmetric
  letI := symmetricOp (K := K)
  letI := S.cartesianOp
  SymmetricTrace.unop I.conway.trace

/-- `Tr^U(f) = [id_Y, (f ι_U)‡] f ι_X`. -/
theorem trace_eq (f : S.sum X U ⟶ S.sum Y U) : (letI := S.monoidal; letI := S.symmetric;
      (I.trace).trace (X := X) (Y := Y) U f) =
    S.inl X U ≫ f ≫ S.desc (𝟙 Y) (I.iterate (S.inr X U ≫ f)) := by
  let := S.monoidal
  let := S.symmetric
  let := symmetricOp (K := K)
  let := S.cartesianOp
  exact (congrArg (fun k : op Y ⟶ op (S.sum Y U) =>
      (k ≫ f.op ≫ (S.inl X U).op).unop)
    (lift_op (A := op Y) (B := op U) (Z := op Y) (𝟙 (op Y))
      (I.iterate (X := U) (Y := Y) (S.inr X U ≫ f)).op)).trans (Category.assoc _ _ _)

end IterationOperator

/-! ## The Kleisli category of a complete Elgot monad -/

section Kleisli

variable {D : Type u} [Category.{v} D] [HasFiniteCoproducts D] (T : Monad D)

/-- **The finite coproducts of the Kleisli category** are those of the base, with the injections
followed by the unit. -/
noncomputable def kleisliCoproducts : ChosenCoproducts (Kleisli T) where
  sum X Y := .mk T (X.of ⨿ Y.of)
  inl X Y := .mk (coprod.inl ≫ T.η.app _)
  inr X Y := .mk (coprod.inr ≫ T.η.app _)
  desc f g := .mk (coprod.desc f.of g.of)
  inl_desc f g := Kleisli.hom_ext (by
    change (coprod.inl ≫ T.η.app _) ≫ kleisliExt T _ = _
    rw [Category.assoc, unit_kleisliExt, coprod.inl_desc])
  inr_desc f g := Kleisli.hom_ext (by
    change (coprod.inr ≫ T.η.app _) ≫ kleisliExt T _ = _
    rw [Category.assoc, unit_kleisliExt, coprod.inr_desc])
  hom_ext {X Y Z a b} h₁ h₂ := Kleisli.hom_ext (by
    have h₁ : (coprod.inl ≫ T.η.app _) ≫ kleisliExt T a.of =
      (coprod.inl ≫ T.η.app _) ≫ kleisliExt T b.of := congrArg Kleisli.Hom.of h₁
    have h₂ : (coprod.inr ≫ T.η.app _) ≫ kleisliExt T a.of =
      (coprod.inr ≫ T.η.app _) ≫ kleisliExt T b.of := congrArg Kleisli.Hom.of h₂
    rw [Category.assoc, Category.assoc, unit_kleisliExt, unit_kleisliExt] at h₁ h₂
    exact coprod.hom_ext h₁ h₂)
  zero := .mk T (⊥_ D)
  fromZero X := .mk (initial.to _)
  zero_ext a b := Kleisli.hom_ext (initial.hom_ext _ _)

namespace CompleteElgotMonad

variable {T} (E : CompleteElgotMonad T)

/-- Naturality, with the Kleisli form of the left injection. -/
theorem naturality_unit {X Y Z : D} (f : X ⟶ T.obj (Y ⨿ X)) (g : Y ⟶ T.obj Z) :
    E.iterate (f ≫ kleisliExt T (coprod.desc (g ≫ kleisliExt T (coprod.inl ≫ T.η.app (Z ⨿ X)))
      (coprod.inr ≫ T.η.app (Z ⨿ X)))) = E.iterate f ≫ kleisliExt T g := by
  rw [E.naturality, map_eq_kleisliExt T (coprod.inl : Z ⟶ Z ⨿ X)]

/-- The codiagonal law, with the Kleisli form of the codiagonal. -/
theorem codiagonal_unit {X Y : D} (h : X ⟶ T.obj ((Y ⨿ X) ⨿ X)) :
    E.iterate (E.iterate h) = E.iterate (h ≫ kleisliExt T (coprod.desc (T.η.app (Y ⨿ X))
      (coprod.inr ≫ T.η.app (Y ⨿ X)))) := by
  rw [E.codiagonal, map_eq_kleisliExt, coprod.desc_comp, Category.id_comp]

/-- **The iteration operator on the Kleisli category** of a complete Elgot monad. -/
noncomputable def iteration : IterationOperator (kleisliCoproducts T) where
  iterate {X Y} f := .mk (E.iterate (X := X.of) (Y := Y.of) f.of)
  fixpoint f := Kleisli.hom_ext (E.fixpoint f.of)
  naturality {X Y Z} f g := Kleisli.hom_ext
    (E.naturality_unit (X := X.of) (Y := Y.of) (Z := Z.of) f.of g.of)
  dinatural f g := Kleisli.hom_ext (E.dinatural f.of g.of)
  codiagonal {X Y} h := Kleisli.hom_ext (E.codiagonal_unit (X := X.of) (Y := Y.of) h.of)

/-- **The trace on `(Kl(T), +, 0)`** of a complete Elgot monad. -/
noncomputable def kleisliTrace : letI := (kleisliCoproducts T).monoidal
    letI := (kleisliCoproducts T).symmetric; SymmetricTrace (Kleisli T) :=
  E.iteration.trace

/-- (34.9): `Tr^U(f) = [η_Y, (f ι_U)‡]⋆ f ι_X`. -/
theorem kleisliTrace_of {X Y U : D} (f : X ⨿ U ⟶ T.obj (Y ⨿ U)) :
    (letI := (kleisliCoproducts T).monoidal; letI := (kleisliCoproducts T).symmetric;
      (E.kleisliTrace).trace (X := .mk T X) (Y := .mk T Y) (.mk T U) (.mk f)).of =
      coprod.inl ≫ f ≫ kleisliExt T (coprod.desc (T.η.app Y) (E.iterate (coprod.inr ≫ f))) := by
  refine (congrArg Kleisli.Hom.of (E.iteration.trace_eq (X := .mk T X) (Y := .mk T Y)
    (U := .mk T U) (.mk f))).trans ?_
  have e : (coprod.inr ≫ T.η.app (X ⨿ U)) ≫ kleisliExt T f = coprod.inr ≫ f := by
    rw [Category.assoc, unit_kleisliExt]
  have e' : (coprod.inl ≫ T.η.app (X ⨿ U)) ≫ kleisliExt T (f ≫ kleisliExt T
      (coprod.desc (T.η.app Y) (E.iterate ((coprod.inr ≫ T.η.app (X ⨿ U)) ≫ kleisliExt T f)))) =
        coprod.inl ≫ f ≫ kleisliExt T (coprod.desc (T.η.app Y)
          (E.iterate (coprod.inr ≫ f))) := by
    rw [e, Category.assoc, unit_kleisliExt]
  exact e'

end CompleteElgotMonad

end Kleisli

end EffectiveDomainTheory
