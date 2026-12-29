import EffectiveDomainTheory.PartialFunctions.Guarded.InverseImages
import EffectiveDomainTheory.PartialFunctions.Guarded.PriorLater

/-!
# Compatible families (Definition 36.6)

`Φ` is the right adjoint of the constant diagram functor `Δ : E → 𝒯`, with
`ΦA = {a ∈ ∏ₙ Aₙ | r_{mn} aₙ = aₘ (m ≤ n)}`.

* **The object** (`InverseDiagram.compatibleObject`). The product and the equations are internal:
  `ΦA` is the subobject of `A^N` of the sequences `a` with `aₙ` at the stage `n` and `aₙ|ₘ = aₘ`.
  We write `familyAt φ n` for the member `aₙ`.
* **A map `ΔZ → A` is a compatible family in context `Z`** (`InverseDiagram.familyEquiv`,
  `InverseDiagram.familiesEquiv`), over any parameter object `X`.
* **`Δ ⊣ Φ`** over `X` (`InverseDiagram.constantFamiliesAdj`), and for the topos of trees itself,
  the case `X = 1` (`InverseDiagram.diagonalAdj`).
* `Φf` acts on every member of a family (`InverseDiagram.familyAt_map`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable {A B : InverseDiagram 𝒩 X}

/-! ## Compatible families in a context -/

/-- **A compatible family** `aₙ ∈ Aₙ` over `x`, with `aₙ|ₘ = aₘ` for `m ≤ n`. -/
structure IsCompatible (x : T ⟶ X) (a : 𝒩.N ⊗ T ⟶ A.total) : Prop where
  stage : a ≫ A.stage = fst _ _
  base : a ≫ A.base = snd _ _ ≫ x
  res : ∀ ⦃S : C⦄ (e : S ⟶ T) (m n : S ⟶ 𝒩.N), 𝒩.le.Factors (lift m n) →
    A.Res (lift n e ≫ a) m (lift m e ≫ a)

/-- **A map `ΔZ → A` is a compatible family in context `Z`.** -/
def familyEquiv (x : T ⟶ X) :
    (constant 𝒩 x ⟶ A) ≃ {a : 𝒩.N ⊗ T ⟶ A.total // IsCompatible x a} where
  toFun f := ⟨f.arrow, f.stage, f.base, fun S e m n h =>
    f.natural (a := (lift n e : S ⟶ 𝒩.N ⊗ T)) (b := (lift m e : S ⟶ 𝒩.N ⊗ T))
      ((constant_res x _ _ _).mpr ⟨by rwa [lift_fst], by rw [lift_snd]⟩)⟩
  invFun a := ⟨a.val, a.property.stage, a.property.base, fun T' w w' m h => by
    obtain ⟨h₁, h₂⟩ := (constant_res x _ _ _).mp h
    have hw : lift (w ≫ fst 𝒩.N T) (w ≫ snd 𝒩.N T) = w := by
      rw [← comp_lift, lift_fst_snd]
      exact Category.comp_id _
    have k := a.property.res (w ≫ snd 𝒩.N T) m (w ≫ fst 𝒩.N T) h₁
    rw [hw, ← h₂] at k
    exact k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The object of compatible families -/

variable (A) in
/-- The graph `{((a, m), b) | b = a|ₘ}` of restriction. -/
def resGraph : Subobject ((A.total ⊗ 𝒩.N) ⊗ A.total) :=
  have : Mono (lift (𝒩.below A.stage).arrow A.restrict) := mono_of_mono_fac (lift_fst _ _)
  Subobject.mk (lift (𝒩.below A.stage).arrow A.restrict)

theorem factors_resGraph (a : T ⟶ A.total) (m : T ⟶ 𝒩.N) (b : T ⟶ A.total) :
    (resGraph A).Factors (lift (lift a m) b) ↔ A.Res a m b := by
  have : Mono (lift (𝒩.below A.stage).arrow A.restrict) := mono_of_mono_fac (lift_fst _ _)
  rw [resGraph, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨w, hw⟩
    change w ≫ lift _ _ = _ at hw
    rw [comp_lift] at hw
    exact ⟨w, by simpa only [lift_fst] using congrArg (· ≫ fst _ _) hw,
      by simpa only [lift_snd] using congrArg (· ≫ snd _ _) hw⟩
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨w, by
      change w ≫ lift _ _ = _
      rw [comp_lift, h₁, h₂]⟩

variable (A) in
/-- **`ΦA`**, as the subobject of `A^N` of the compatible sequences. -/
def familyLocus : Subobject ((ihom 𝒩.N).obj A.total) :=
  forallOn ρ 𝒩.N (equalizerSubobject (FunctionValue.app (snd _ _) (fst _ _) ≫ A.stage) (fst _ _)) ⊓
    includesOn ρ (𝒩.N ⊗ 𝒩.N) (pull (fst _ _) 𝒩.le)
      (pull (lift (lift (FunctionValue.app (snd _ _) (fst _ _ ≫ snd _ _)) (fst _ _ ≫ fst _ _))
        (FunctionValue.app (snd _ _) (fst _ _ ≫ fst _ _))) (resGraph A))

theorem factors_familyLocus (φ : T ⟶ (ihom 𝒩.N).obj A.total) :
    (familyLocus ρ A).Factors φ ↔
      (∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), FunctionValue.app (e ≫ φ) n ≫ A.stage = n) ∧
        ∀ ⦃S : C⦄ (e : S ⟶ T) (m n : S ⟶ 𝒩.N), 𝒩.le.Factors (lift m n) →
          A.Res (FunctionValue.app (e ≫ φ) n) m (FunctionValue.app (e ≫ φ) m) := by
  rw [familyLocus, holds_inf, holds_forallOn, holds_includesOn]
  refine and_congr ?_ ?_
  · refine forall₃_congr fun S e n => ?_
    rw [equalizerSubobject_factors_iff, ← Category.assoc, FunctionValue.comp_app, lift_snd,
      lift_fst]
  · have key : ∀ {S : C} (e : S ⟶ T) (m n : S ⟶ 𝒩.N),
        ((pull (fst _ _) 𝒩.le : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (ihom 𝒩.N).obj A.total)).Factors
            (lift (lift m n) (e ≫ φ)) ↔ 𝒩.le.Factors (lift m n)) ∧
          ((pull (lift (lift (FunctionValue.app (snd _ _) (fst _ _ ≫ snd _ _)) (fst _ _ ≫ fst _ _))
            (FunctionValue.app (snd _ _) (fst _ _ ≫ fst _ _))) (resGraph A)).Factors
              (lift (lift m n) (e ≫ φ)) ↔
            A.Res (FunctionValue.app (e ≫ φ) n) m (FunctionValue.app (e ≫ φ) m)) := by
      intro S e m n
      constructor
      · rw [holds_pull, lift_fst]
      · rw [holds_pull, comp_lift, comp_lift, FunctionValue.comp_app, FunctionValue.comp_app,
          lift_snd, lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd, factors_resGraph]
    constructor
    · intro h S e m n hmn
      exact (key e m n).2.mp (h e (lift m n) ((key e m n).1.mpr hmn))
    · intro h S e p hp
      obtain ⟨m, n, rfl⟩ := exists_eq_lift p
      exact (key e m n).2.mpr (h e m n ((key e m n).1.mp hp))

variable (A) in
/-- The object `ΦA` of compatible families. -/
abbrev compatibleObject : C := (familyLocus ρ A : C)

variable {ρ}

/-- The member `aₙ` of a compatible family. -/
def familyAt (φ : T ⟶ compatibleObject ρ A) (n : T ⟶ 𝒩.N) : T ⟶ A.total :=
  FunctionValue.app (φ ≫ (familyLocus ρ A).arrow) n

theorem comp_familyAt (e : S ⟶ T) (φ : T ⟶ compatibleObject ρ A) (n : T ⟶ 𝒩.N) :
    e ≫ familyAt φ n = familyAt (e ≫ φ) (e ≫ n) := by
  rw [familyAt, familyAt, FunctionValue.comp_app, Category.assoc]

theorem family_ext {φ ψ : T ⟶ compatibleObject ρ A}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), familyAt (e ≫ φ) n = familyAt (e ≫ ψ) n) :
    φ = ψ :=
  (cancel_mono (familyLocus ρ A).arrow).mp (FunctionValue.app_ext fun S e n => by
    have k := h e n
    simpa only [familyAt, Category.assoc] using k)

theorem familyAt_stage (φ : T ⟶ compatibleObject ρ A) (n : T ⟶ 𝒩.N) :
    familyAt φ n ≫ A.stage = n := by
  have k := ((factors_familyLocus ρ _).mp (Subobject.factors_comp_arrow φ)).1 (𝟙 T) n
  rwa [Category.id_comp] at k

theorem familyAt_res (φ : T ⟶ compatibleObject ρ A) {m n : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift m n)) :
    A.Res (familyAt φ n) m (familyAt φ m) := by
  have k := ((factors_familyLocus ρ _).mp (Subobject.factors_comp_arrow φ)).2 (𝟙 T) m n h
  rwa [Category.id_comp] at k

variable (ρ A) in
/-- The base point of a family, which is that of each member. -/
def familiesBase : compatibleObject ρ A ⟶ X := familyAt (𝟙 _) (𝒩.zeroAt _) ≫ A.base

theorem familyAt_base (φ : T ⟶ compatibleObject ρ A) (n : T ⟶ 𝒩.N) :
    familyAt φ n ≫ A.base = φ ≫ familiesBase ρ A := by
  rw [familiesBase, ← Category.assoc, comp_familyAt, Category.comp_id, 𝒩.comp_zeroAt]
  exact (familyAt_res φ (𝒩.zero_le n)).base.symm

/-- The members of a family in context `T`, as one arrow. -/
def familyArrow (φ : T ⟶ compatibleObject ρ A) : 𝒩.N ⊗ T ⟶ A.total :=
  familyAt (snd _ _ ≫ φ) (fst _ _)

theorem familyArrow_app (φ : T ⟶ compatibleObject ρ A) (e : S ⟶ T) (n : S ⟶ 𝒩.N) :
    lift n e ≫ familyArrow φ = familyAt (e ≫ φ) n := by
  rw [familyArrow, comp_familyAt, lift_snd_assoc, lift_fst]

theorem familyArrow_compatible (φ : T ⟶ compatibleObject ρ A) :
    IsCompatible (φ ≫ familiesBase ρ A) (familyArrow φ) where
  stage := familyAt_stage _ _
  base := by rw [familyArrow, familyAt_base, Category.assoc]
  res S e m n h := by
    rw [familyArrow_app, familyArrow_app]
    exact familyAt_res _ h

theorem exists_compatible {x : T ⟶ X} {a : 𝒩.N ⊗ T ⟶ A.total} (h : IsCompatible x a) :
    ∃ φ : T ⟶ compatibleObject ρ A, ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      familyAt (e ≫ φ) n = lift n e ≫ a := by
  have hv : ∀ {S : C} (e : S ⟶ T) (n : S ⟶ 𝒩.N),
      FunctionValue.app (e ≫ FunctionValue.lam a) n = lift n e ≫ a := fun e n =>
    FunctionValue.app_lam a e n
  have hf : (familyLocus ρ A).Factors (FunctionValue.lam a) := by
    refine (factors_familyLocus ρ _).mpr ⟨fun S e n => ?_, fun S e m n hmn => ?_⟩
    · rw [hv, Category.assoc, h.stage, lift_fst]
    · rw [hv, hv]
      exact h.res e m n hmn
  refine ⟨(familyLocus ρ A).factorThru _ hf, fun S e n => ?_⟩
  rw [familyAt, Category.assoc, Subobject.factorThru_arrow _ _ hf, hv]

/-- **A generalized element of `ΦA` is a compatible family**, with the same base point. -/
def familiesEquiv (x : T ⟶ X) : {φ : T ⟶ compatibleObject ρ A // φ ≫ familiesBase ρ A = x} ≃
    {a : 𝒩.N ⊗ T ⟶ A.total // IsCompatible x a} where
  toFun φ := ⟨familyArrow φ.val, by
    have k := familyArrow_compatible φ.val
    rwa [φ.property] at k⟩
  invFun a := ⟨(exists_compatible (ρ := ρ) a.property).choose, by
    have k := (exists_compatible (ρ := ρ) a.property).choose_spec (𝟙 T) (𝒩.zeroAt T)
    rw [Category.id_comp] at k
    rw [← familyAt_base _ (𝒩.zeroAt T), k, Category.assoc, a.property.base, lift_snd_assoc,
      Category.id_comp]⟩
  left_inv φ := Subtype.ext (family_ext fun S e n => by
    have h : IsCompatible x (familyArrow φ.val) := by
      have k := familyArrow_compatible φ.val
      rwa [φ.property] at k
    exact ((exists_compatible (ρ := ρ) h).choose_spec e n).trans (familyArrow_app φ.val e n))
  right_inv a := Subtype.ext (by
    have k := (exists_compatible (ρ := ρ) a.property).choose_spec (snd _ _) (fst _ _)
    rw [lift_fst_snd, Category.id_comp] at k
    exact k)

/-! ## The adjunction -/

section Adjunction

variable (ρ) in
/-- Morphisms `ΔZ → A` over `X` are arrows `Z → ΦA` over `X`. -/
def constantHomEquiv (Z : Over X) (A : InverseDiagram 𝒩 X) :
    ((constantFunctor X 𝒩).obj Z ⟶ A) ≃ (Z ⟶ Over.mk (familiesBase ρ A)) :=
  ((familyEquiv Z.hom).trans (familiesEquiv (ρ := ρ) Z.hom).symm).trans
    { toFun := fun φ => Over.homMk φ.val φ.property
      invFun := fun f => ⟨f.left, Over.w f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem constantHomEquiv_at (Z : Over X) (f : (constantFunctor X 𝒩).obj Z ⟶ A) (e : S ⟶ Z.left)
    (n : S ⟶ 𝒩.N) : familyAt (e ≫ (constantHomEquiv ρ Z A f).left) n =
      (lift n e : S ⟶ 𝒩.N ⊗ Z.left) ≫ f.arrow :=
  (exists_compatible (ρ := ρ) (familyEquiv Z.hom f).property).choose_spec e n

theorem constantHomEquiv_natural (Z Z' : Over X) (A : InverseDiagram 𝒩 X) (g : Z' ⟶ Z)
    (f : (constantFunctor X 𝒩).obj Z ⟶ A) :
    constantHomEquiv ρ Z' A ((constantFunctor X 𝒩).map g ≫ f) = g ≫ constantHomEquiv ρ Z A f := by
  refine Over.OverMorphism.ext (family_ext fun S e n => ?_)
  rw [constantHomEquiv_at, Over.comp_left, ← Category.assoc, constantHomEquiv_at, comp_arrow]
  change (lift n e : S ⟶ 𝒩.N ⊗ Z'.left) ≫ (𝒩.N ◁ g.left) ≫ f.arrow = _
  rw [lift_whiskerLeft_assoc]

variable (ρ X 𝒩) in
/-- **`Φ`** on diagrams over `X`, with values over `X`. -/
def familiesOver : InverseDiagram 𝒩 X ⥤ Over X :=
  Adjunction.rightAdjointOfEquiv (constantHomEquiv ρ) fun Z' Z A g f =>
    constantHomEquiv_natural Z Z' A g f

variable (ρ X 𝒩) in
/-- **`Δ ⊣ Φ`** over the parameter object `X`. -/
def constantFamiliesAdj : constantFunctor X 𝒩 ⊣ familiesOver ρ X 𝒩 :=
  Adjunction.adjunctionOfEquivRight (constantHomEquiv ρ) fun Z' Z A g f =>
    constantHomEquiv_natural Z Z' A g f

theorem familiesOver_obj : (familiesOver ρ X 𝒩).obj A = Over.mk (familiesBase ρ A) := rfl

/-- **`Φf` acts on every member.** -/
theorem familyAt_map (f : A ⟶ B) (φ : T ⟶ compatibleObject ρ A) (n : T ⟶ 𝒩.N) :
    familyAt (φ ≫ ((familiesOver ρ X 𝒩).map f).left) n = familyAt φ n ≫ f.arrow := by
  let i := (constantHomEquiv ρ (Over.mk (familiesBase ρ A)) A).symm (𝟙 _)
  refine (constantHomEquiv_at (ρ := ρ) (Over.mk (familiesBase ρ A)) (i ≫ f) φ n).trans ?_
  rw [comp_arrow, ← Category.assoc]
  refine congrArg (· ≫ f.arrow) ?_
  refine (constantHomEquiv_at (ρ := ρ) (Over.mk (familiesBase ρ A)) i φ n).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun φ => familyAt φ n) (Category.comp_id φ)

variable (𝒩) in
/-- **The constant diagram functor** `Δ : E → 𝒯`. -/
def diagonal : C ⥤ InverseDiagram 𝒩 (𝟙_ C) :=
  (Over.equivalenceOfIsTerminal (isTerminalTensorUnit (C := C))).inverse ⋙
    constantFunctor (𝟙_ C) 𝒩

variable (ρ 𝒩) in
/-- **`Φ : 𝒯 → E`**, the functor of compatible families. -/
def compatibleFamilies : InverseDiagram 𝒩 (𝟙_ C) ⥤ C :=
  familiesOver ρ (𝟙_ C) 𝒩 ⋙
    (Over.equivalenceOfIsTerminal (isTerminalTensorUnit (C := C))).functor

variable (ρ 𝒩) in
/-- **Definition 36.6: `Φ` is right adjoint to `Δ : E → 𝒯`.** -/
def diagonalAdj : diagonal 𝒩 ⊣ compatibleFamilies ρ 𝒩 :=
  (Over.equivalenceOfIsTerminal (isTerminalTensorUnit (C := C))).symm.toAdjunction.comp
    (constantFamiliesAdj ρ (𝟙_ C) 𝒩)

/-- `ΦA` is the object of compatible families of `A`. -/
theorem compatibleFamilies_obj (A : InverseDiagram 𝒩 (𝟙_ C)) :
    (compatibleFamilies ρ 𝒩).obj A = compatibleObject ρ A := rfl

end Adjunction

end InverseDiagram

end EffectiveDomainTheory
