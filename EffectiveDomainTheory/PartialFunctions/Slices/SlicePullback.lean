import EffectiveDomainTheory.PartialFunctions.Slices.SliceClosed
import EffectiveDomainTheory.OrderTheory.OmegaEnrichment

/-!
# Reindexing between slices (§33.2)

For `u : T → S`, pullback `u* : E/S → E/T` has the left adjoint `Σ_u : E/T → E/S`, composition
with `u`. A generalized element of `u* X` at a stage `B` over `T` is a generalized element of
`X` at the stage `Σ_u B` over `S`. Every stage over `S` mapping to `Σ_u B` is, up to the
identity of underlying objects, of the form `Σ_u V`, and regular covers correspond.

Subobjects, binary products and parametrized families pull back along `u*` by pulling back
their underlying subobjects in `E`; their test-context truth is the truth of the original at
the corresponding element over `S`. In particular `u*` carries internal Ω-categories over `S`
to internal Ω-categories over `T`, which is the first step of the statement that the
constructions of Chapter 6 are stable under change of parameter context.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable {S T : C} (u : T ⟶ S)

/-! ## Generalized elements of a reindexed object -/

/-- Reindexing `u* : E/S → E/T`. -/
abbrev reindex : Over S ⥤ Over T := Over.pullback u

/-- Its left adjoint `Σ_u : E/T → E/S`. -/
abbrev push : Over T ⥤ Over S := Over.map u

variable {u}

/-- A generalized element of `u* X` at `B`, as a generalized element of `X` at `Σ_u B`. -/
def toS {B : Over T} {X : Over S} (x : B ⟶ (reindex u).obj X) : (push u).obj B ⟶ X :=
  Over.homMk (x.left ≫ pullback.fst X.hom u) (by
    change (x.left ≫ pullback.fst X.hom u) ≫ X.hom = B.hom ≫ u
    rw [Category.assoc, pullback.condition, ← Over.w x, Category.assoc]
    rfl)

/-- The inverse of `toS`. -/
def ofS {B : Over T} {X : Over S} (a : (push u).obj B ⟶ X) : B ⟶ (reindex u).obj X :=
  Over.homMk (pullback.lift a.left B.hom (Over.w a)) (pullback.lift_snd _ _ _)

@[simp] theorem toS_left {B : Over T} {X : Over S} (x : B ⟶ (reindex u).obj X) :
    (toS x).left = x.left ≫ pullback.fst X.hom u := rfl

@[simp] theorem toS_ofS {B : Over T} {X : Over S} (a : (push u).obj B ⟶ X) :
    toS (ofS a) = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[simp] theorem ofS_toS {B : Over T} {X : Over S} (x : B ⟶ (reindex u).obj X) :
    ofS (toS x) = x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm

variable (u) in
/-- `(B → u* X) ≃ (Σ_u B → X)`. -/
def eltEquiv (B : Over T) (X : Over S) : (B ⟶ (reindex u).obj X) ≃ ((push u).obj B ⟶ X) where
  toFun := toS
  invFun := ofS
  left_inv := ofS_toS
  right_inv := toS_ofS

theorem toS_injective {B : Over T} {X : Over S} {x y : B ⟶ (reindex u).obj X}
    (h : toS x = toS y) : x = y :=
  (eltEquiv u B X).injective h

theorem toS_comp {V B : Over T} {X : Over S} (e : V ⟶ B) (x : B ⟶ (reindex u).obj X) :
    toS (e ≫ x) = (push u).map e ≫ toS x :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

theorem toS_comp_map {B : Over T} {X Y : Over S} (x : B ⟶ (reindex u).obj X) (f : X ⟶ Y) :
    toS (x ≫ (reindex u).map f) = toS x ≫ f := by
  apply Over.OverMorphism.ext
  simp only [toS_left, Over.comp_left, Over.pullback_map_left, Category.assoc,
    pullback.lift_fst]

theorem ofS_comp {V B : Over T} {X : Over S} (e : V ⟶ B) (a : (push u).obj B ⟶ X) :
    ofS ((push u).map e ≫ a) = e ≫ ofS a :=
  toS_injective (by rw [toS_ofS, toS_comp, toS_ofS])

/-! ## Stages over `Σ_u B` -/

/-- A stage over `S` with a map to `Σ_u B`, as a stage over `T`. -/
abbrev liftStage {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) : Over T :=
  Over.mk (j.left ≫ B.hom)

/-- Its map to `B`. -/
abbrev liftMap {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) : liftStage j ⟶ B :=
  Over.homMk j.left

/-- `Σ_u` of the lifted stage is the original stage. -/
def liftIso {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (push u).obj (liftStage j) ≅ V :=
  Over.isoMk (Iso.refl V.left) (by
    change 𝟙 V.left ≫ V.hom = (j.left ≫ B.hom) ≫ u
    rw [Category.id_comp, Category.assoc]
    exact (Over.w j).symm)

omit [Regular C] in
@[simp] theorem liftIso_hom_left {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (liftIso j).hom.left = 𝟙 V.left := rfl

omit [Regular C] in
@[simp] theorem liftIso_inv_left {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (liftIso j).inv.left = 𝟙 V.left := rfl

omit [Regular C] in
theorem liftIso_hom_comp {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (liftIso j).hom ≫ j = (push u).map (liftMap j) :=
  Over.OverMorphism.ext (Category.id_comp _)

/-! ## Regular covers -/

theorem isRegularEpi_push_iff {V B : Over T} (e : V ⟶ B) :
    IsRegularEpi ((push u).map e) ↔ IsRegularEpi e := by
  rw [isRegularEpi_iff_left, isRegularEpi_iff_left]
  rfl

instance {V B : Over T} (e : V ⟶ B) [IsRegularEpi e] : IsRegularEpi ((push u).map e) :=
  (isRegularEpi_push_iff e).mpr inferInstance

theorem isRegularEpi_liftMap {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B)
    [IsRegularEpi j] : IsRegularEpi (liftMap j) := by
  have : IsRegularEpi (liftMap j).left := isRegularEpi_left j
  exact isRegularEpi_of_left (liftMap j)

omit [Regular C] in
/-- `Σ_u` of the lifted stage is literally the original stage. -/
theorem push_liftStage {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (push u).obj (liftStage j) = V := by
  change Over.mk ((j.left ≫ B.hom) ≫ u) = Over.mk V.hom
  rw [Category.assoc]
  exact congrArg Over.mk (Over.w j)

omit [Regular C] in
theorem push_liftMap {B : Over T} {V : Over S} (j : V ⟶ (push u).obj B) :
    (push u).map (liftMap j) = eqToHom (push_liftStage j) ≫ j := by
  apply Over.OverMorphism.ext
  simp

omit [Regular C] in
theorem of_eqToHom {Z V₁ V₂ : Over S} (e : V₁ = V₂) (j : V₂ ⟶ Z)
    {Φ : ∀ ⦃V : Over S⦄, (V ⟶ Z) → Prop} (h : Φ (eqToHom e ≫ j)) : Φ j := by
  subst e
  simpa using h

omit [Regular C] in
theorem to_eqToHom {Z V₁ V₂ : Over S} (e : V₁ = V₂) (j : V₂ ⟶ Z)
    {Φ : ∀ ⦃V : Over S⦄, (V ⟶ Z) → Prop} (h : Φ j) : Φ (eqToHom e ≫ j) := by
  subst e
  simpa using h

omit [Regular C] in
/-- A statement about all stages over `Σ_u B` is a statement about all stages over `B`. -/
theorem forall_push {B : Over T} {Φ : ∀ ⦃V : Over S⦄, (V ⟶ (push u).obj B) → Prop} :
    (∀ ⦃V : Over S⦄ (j : V ⟶ (push u).obj B), Φ j) ↔
      ∀ ⦃W : Over T⦄ (k : W ⟶ B), Φ ((push u).map k) :=
  ⟨fun h _ k => h _, fun h _ j => of_eqToHom (push_liftStage j) j (by
    rw [← push_liftMap]
    exact h _)⟩

theorem forall_elt {W : Over T} {X : Over S} {φ : ((push u).obj W ⟶ X) → Prop} :
    (∀ a : (push u).obj W ⟶ X, φ a) ↔ ∀ a : W ⟶ (reindex u).obj X, φ (toS a) :=
  ⟨fun h a => h _, fun h a => by simpa only [toS_ofS] using h (ofS a)⟩

theorem exists_elt {W : Over T} {X : Over S} {φ : ((push u).obj W ⟶ X) → Prop} :
    (∃ a : (push u).obj W ⟶ X, φ a) ↔ ∃ a : W ⟶ (reindex u).obj X, φ (toS a) :=
  ⟨fun ⟨a, h⟩ => ⟨ofS a, by simpa only [toS_ofS] using h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

/-- Local truth over `B` is local truth over `Σ_u B`. -/
theorem locally_push_iff {B : Over T} {P : ∀ ⦃V : Over T⦄, (V ⟶ B) → Prop}
    {Q : ∀ ⦃V : Over S⦄, (V ⟶ (push u).obj B) → Prop}
    (hPQ : ∀ ⦃V : Over T⦄ (e : V ⟶ B), P e ↔ Q ((push u).map e)) :
    Locally B P ↔ Locally ((push u).obj B) Q := by
  constructor
  · rintro ⟨V, e, he, h⟩
    exact ⟨_, (push u).map e, inferInstance, (hPQ e).mp h⟩
  · rintro ⟨V, e, he, h⟩
    refine ⟨liftStage e, liftMap e, isRegularEpi_liftMap e, (hPQ _).mpr ?_⟩
    rw [push_liftMap]
    exact to_eqToHom (push_liftStage e) e h

/-! ## Subobjects -/

variable (u) in
/-- The reindexed subobject `u* P`. -/
def pb {X : Over S} (P : Subobject X) : Subobject ((reindex u).obj X) :=
  raise (pull (pullback.fst X.hom u) (lower P))

theorem factors_pb {X : Over S} (P : Subobject X) {B : Over T} (x : B ⟶ (reindex u).obj X) :
    (pb u P).Factors x ↔ P.Factors (toS x) := by
  rw [pb, factors_raise, holds_pull, ← factors_lower]
  rfl

/-! ## Binary products -/

variable (u) in
/-- The comparison `u* X ×_T u* Y → X ×_S Y` of underlying objects. -/
def prodLeft (X Y : Over S) :
    ((reindex u).obj X ⊗ (reindex u).obj Y).left ⟶ (X ⊗ Y).left :=
  pullback.lift
    (pullback.fst ((reindex u).obj X).hom ((reindex u).obj Y).hom ≫ pullback.fst X.hom u)
    (pullback.snd ((reindex u).obj X).hom ((reindex u).obj Y).hom ≫ pullback.fst Y.hom u) (by
      have h₁ := pullback.condition (f := X.hom) (g := u)
      have h₂ := pullback.condition (f := Y.hom) (g := u)
      have h₃ := pullback.condition (f := ((reindex u).obj X).hom)
        (g := ((reindex u).obj Y).hom)
      rw [Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ u) h₃)

theorem lift_left_prodLeft {B : Over T} {X Y : Over S} (x : B ⟶ (reindex u).obj X)
    (y : B ⟶ (reindex u).obj Y) :
    (lift x y).left ≫ prodLeft u X Y = (lift (toS x) (toS y)).left := by
  apply pullback.hom_ext <;>
    simp [prodLeft]

variable (u) in
/-- A relation over `S` reindexed to a relation over `T`. -/
def pbProd {X Y : Over S} (M : Subobject (X ⊗ Y)) :
    Subobject ((reindex u).obj X ⊗ (reindex u).obj Y) :=
  raise (pull (prodLeft u X Y) (lower M))

theorem factors_pbProd {X Y : Over S} (M : Subobject (X ⊗ Y)) {B : Over T}
    (x : B ⟶ (reindex u).obj X) (y : B ⟶ (reindex u).obj Y) :
    (pbProd u M).Factors (lift x y) ↔ M.Factors (lift (toS x) (toS y)) := by
  rw [pbProd, factors_raise, holds_pull, lift_left_prodLeft, ← factors_lower]

/-! ## Parametrized families -/

variable (u) in
/-- The comparison `u* X ×_T B → X ×_S Σ_u B` of underlying objects (an isomorphism). -/
def famLeft (X : Over S) (B : Over T) :
    ((reindex u).obj X ⊗ B).left ⟶ (X ⊗ (push u).obj B).left :=
  pullback.lift (pullback.fst ((reindex u).obj X).hom B.hom ≫ pullback.fst X.hom u)
    (pullback.snd ((reindex u).obj X).hom B.hom) (by
      have h₁ := pullback.condition (f := X.hom) (g := u)
      have h₃ := pullback.condition (f := ((reindex u).obj X).hom) (g := B.hom)
      change (pullback.fst _ _ ≫ pullback.fst X.hom u) ≫ X.hom = pullback.snd _ _ ≫ B.hom ≫ u
      rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ u) h₃)

variable (u) in
/-- The inverse comparison. -/
def famInv (X : Over S) (B : Over T) :
    (X ⊗ (push u).obj B).left ⟶ ((reindex u).obj X ⊗ B).left :=
  pullback.lift
    (pullback.lift (pullback.fst X.hom ((push u).obj B).hom)
      (pullback.snd X.hom ((push u).obj B).hom ≫ B.hom)
      ((pullback.condition (f := X.hom) (g := ((push u).obj B).hom)).trans
        (Category.assoc _ _ _).symm))
    (pullback.snd X.hom ((push u).obj B).hom) (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)] theorem famLeft_famInv (X : Over S) (B : Over T) :
    famLeft u X B ≫ famInv u X B = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [famLeft, famInv]
    · simp only [famLeft, famInv, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.id_comp]
      rw [pullback.lift_snd_assoc]
      exact (pullback.condition (f := ((reindex u).obj X).hom) (g := B.hom)).symm
  · simp [famLeft, famInv]

@[reassoc (attr := simp)] theorem famInv_famLeft (X : Over S) (B : Over T) :
    famInv u X B ≫ famLeft u X B = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [famLeft, famInv]

theorem lift_left_famLeft {V B : Over T} {X : Over S} (a : V ⟶ (reindex u).obj X)
    (j : V ⟶ B) : (lift a j).left ≫ famLeft u X B = (lift (toS a) ((push u).map j)).left := by
  apply pullback.hom_ext <;> simp [famLeft]

variable (u) in
/-- A family over `S` parametrized by `Σ_u B`, reindexed to a family over `T`
parametrized by `B`. -/
def pbFam {X : Over S} {B : Over T} (F : Subobject (X ⊗ (push u).obj B)) :
    Subobject ((reindex u).obj X ⊗ B) :=
  raise (pull (famLeft u X B) (lower F))

variable (u) in
/-- The inverse correspondence of families. -/
def unpbFam {X : Over S} {B : Over T} (G : Subobject ((reindex u).obj X ⊗ B)) :
    Subobject (X ⊗ (push u).obj B) :=
  raise (pull (famInv u X B) (lower G))

@[simp] theorem pbFam_unpbFam {X : Over S} {B : Over T} (G : Subobject ((reindex u).obj X ⊗ B)) :
    pbFam u (unpbFam u G) = G := by
  rw [pbFam, unpbFam, lower_raise]
  simp only [pull, ← Subobject.pullback_comp, famLeft_famInv, Subobject.pullback_id,
    raise_lower]

@[simp] theorem unpbFam_pbFam {X : Over S} {B : Over T} (F : Subobject (X ⊗ (push u).obj B)) :
    unpbFam u (pbFam u F) = F := by
  rw [pbFam, unpbFam, lower_raise]
  simp only [pull, ← Subobject.pullback_comp, famInv_famLeft, Subobject.pullback_id,
    raise_lower]

theorem holds_pbFam {X : Over S} {B V : Over T} (F : Subobject (X ⊗ (push u).obj B))
    (a : V ⟶ (reindex u).obj X) (j : V ⟶ B) :
    (pbFam u F).Factors (lift a j) ↔ F.Factors (lift (toS a) ((push u).map j)) := by
  rw [pbFam, factors_raise, holds_pull, lift_left_famLeft, ← factors_lower]

end EffectiveDomainTheory.Slice
