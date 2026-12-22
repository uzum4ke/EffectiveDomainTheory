import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Conway operators and traces (§34.1)

The external categorical definitions used by Theorem 34.3, Proposition 34.7 and Theorem 34.12.

* `SymmetricTrace`: a trace on a symmetric monoidal category, in the standard sense of Joyal,
  Street and Verity: tightening, sliding, vanishing, superposing and yanking.
* `ConwayOperator`: a parametrized operator `F ↦ F†` on a cartesian category, for
  `F : X × A → A`, satisfying the fixed-point and parameter equations, dinaturality (34.3) and the
  double-dagger equation.
* `ConwayOperator.bekic`: the Bekić identity follows from these equations. Writing the equation for
  `A × B` as a diagonal, the inner and outer recursions are each solved by dinaturality.
* `ConwayOperator.trace`: **a Conway operator determines a trace for the cartesian product**, by
  (34.2): `Tr(h) = π_Y h ∘ ⟨id, (π_A h)†⟩`. The operator is recovered from the trace as
  `F† = Tr(Δ ∘ F)` (`ConwayOperator.trace_diag`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- A trace on a symmetric monoidal category. -/
structure SymmetricTrace (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] where
  /-- `Tr^U_{X,Y} : D(X ⊗ U, Y ⊗ U) → D(X, Y)`. -/
  trace : ∀ {X Y : D} (U : D), (X ⊗ U ⟶ Y ⊗ U) → (X ⟶ Y)
  /-- Tightening in the domain. -/
  tighten_left : ∀ {X X' Y U : D} (g : X' ⟶ X) (f : X ⊗ U ⟶ Y ⊗ U),
    trace U (g ▷ U ≫ f) = g ≫ trace U f
  /-- Tightening in the codomain. -/
  tighten_right : ∀ {X Y Y' U : D} (f : X ⊗ U ⟶ Y ⊗ U) (h : Y ⟶ Y'),
    trace U (f ≫ h ▷ U) = trace U f ≫ h
  /-- Sliding: dinaturality in the feedback object. -/
  sliding : ∀ {X Y U V : D} (f : X ⊗ U ⟶ Y ⊗ V) (g : V ⟶ U),
    trace U (f ≫ Y ◁ g) = trace V (X ◁ g ≫ f)
  /-- Vanishing for the unit. -/
  vanishing_unit : ∀ {X Y : D} (f : X ⊗ 𝟙_ D ⟶ Y ⊗ 𝟙_ D),
    trace (𝟙_ D) f = (ρ_ X).inv ≫ f ≫ (ρ_ Y).hom
  /-- Vanishing for tensor products. -/
  vanishing_tensor : ∀ {X Y U V : D} (f : (X ⊗ U) ⊗ V ⟶ (Y ⊗ U) ⊗ V),
    trace (U ⊗ V) ((α_ X U V).inv ≫ f ≫ (α_ Y U V).hom) = trace U (trace V f)
  /-- Superposing. -/
  superposing : ∀ {X Y U : D} (Z : D) (f : X ⊗ U ⟶ Y ⊗ U),
    trace U ((α_ Z X U).hom ≫ Z ◁ f ≫ (α_ Z Y U).inv) = Z ◁ trace U f
  /-- Yanking. -/
  yanking : ∀ U : D, trace U (β_ U U).hom = 𝟙 U

/-- A Conway operator on a cartesian category. -/
structure ConwayOperator (D : Type u) [Category.{v} D] [CartesianMonoidalCategory D] where
  /-- `F ↦ F†`. -/
  dagger : ∀ {X A : D}, (X ⊗ A ⟶ A) → (X ⟶ A)
  /-- The fixed-point equation `F ∘ ⟨id, F†⟩ = F†`. -/
  fixed : ∀ {X A : D} (F : X ⊗ A ⟶ A), lift (𝟙 X) (dagger F) ≫ F = dagger F
  /-- The parameter equation `(F ∘ (h × id))† = F† ∘ h`. -/
  param : ∀ {X Y A : D} (h : Y ⟶ X) (F : X ⊗ A ⟶ A), dagger (h ▷ A ≫ F) = h ≫ dagger F
  /-- Dinaturality (34.3): `(g ∘ ⟨π, f⟩)† = g ∘ ⟨id, (f ∘ ⟨π, g⟩)†⟩`. -/
  dinatural : ∀ {X A B : D} (f : X ⊗ A ⟶ B) (g : X ⊗ B ⟶ A),
    dagger (lift (fst X A) f ≫ g) = lift (𝟙 X) (dagger (lift (fst X B) g ≫ f)) ≫ g
  /-- The double-dagger equation `(h†)† = (h ∘ (id × Δ))†`. -/
  diagonal : ∀ {X A : D} (h : (X ⊗ A) ⊗ A ⟶ A),
    dagger (dagger h) = dagger (lift (𝟙 (X ⊗ A)) (snd X A) ≫ h)

namespace ConwayOperator

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] (K : ConwayOperator D)
variable {X Y A B U V : D}

/-- The inner solution `b(x, d) = μe. g(x, d, e)` of a simultaneous equation. -/
def inner (f : X ⊗ (A ⊗ B) ⟶ A ⊗ B) : X ⊗ A ⟶ B :=
  K.dagger ((α_ X A B).hom ≫ f ≫ snd A B)

/-- The right-hand side with the inner solution substituted, `(x, d) ↦ (f, g)(x, d, b(x, d))`. -/
def substituted (f : X ⊗ (A ⊗ B) ⟶ A ⊗ B) : X ⊗ A ⟶ A ⊗ B :=
  lift (𝟙 (X ⊗ A)) (K.inner f) ≫ (α_ X A B).hom ≫ f

/-- The outer solution `a(x) = μd. f(x, d, b(x, d))`. -/
def outer (f : X ⊗ (A ⊗ B) ⟶ A ⊗ B) : X ⟶ A := K.dagger (K.substituted f ≫ fst A B)

theorem substituted_snd (f : X ⊗ (A ⊗ B) ⟶ A ⊗ B) : K.substituted f ≫ snd A B = K.inner f := by
  have h := K.fixed ((α_ X A B).hom ≫ f ≫ snd A B)
  simpa only [substituted, inner, Category.assoc] using h

/-- **The Bekić identity** for a Conway operator. -/
theorem bekic (f : X ⊗ (A ⊗ B) ⟶ A ⊗ B) :
    K.dagger f = lift (K.outer f) (lift (𝟙 X) (K.outer f) ≫ K.inner f) := by
  -- `G((x, (d, e)), e') = f(x, (d, e'))`.
  let G : (X ⊗ (A ⊗ B)) ⊗ B ⟶ A ⊗ B :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _)) ≫ f
  let p : (X ⊗ (A ⊗ B)) ⊗ (A ⊗ B) ⟶ B := snd _ _ ≫ snd _ _
  let k : X ⊗ (A ⊗ B) ⟶ X ⊗ A := lift (fst _ _) (snd _ _ ≫ fst _ _)
  have hdiag : lift (𝟙 (X ⊗ (A ⊗ B))) (snd X (A ⊗ B)) ≫ lift (fst _ _) p ≫ G = f := by
    have h : lift (𝟙 (X ⊗ (A ⊗ B))) (snd X (A ⊗ B)) ≫ lift (fst _ _) p ≫
        lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _)) =
          𝟙 (X ⊗ (A ⊗ B)) := by
      ext <;> simp [p]
    calc _ = (lift (𝟙 (X ⊗ (A ⊗ B))) (snd X (A ⊗ B)) ≫ lift (fst _ _) p ≫
          lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _))) ≫ f := by
            simp only [G, Category.assoc]
      _ = f := by rw [h, Category.id_comp]
  -- the inner recursion
  have hG : lift (fst _ _) G ≫ p = k ▷ B ≫ (α_ X A B).hom ≫ f ≫ snd A B := by
    have h : lift (fst (X ⊗ (A ⊗ B)) B ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _)) = k ▷ B ≫ (α_ X A B).hom := by
      ext <;> simp [k]
    simp only [p, lift_snd_assoc, G, Category.assoc]
    rw [← Category.assoc, h]
    simp only [Category.assoc]
  have hin : K.dagger (lift (fst _ _) p ≫ G) = k ≫ K.substituted f := by
    rw [K.dinatural p G, hG, K.param]
    have h : lift (𝟙 (X ⊗ (A ⊗ B))) (k ≫ K.inner f) ≫
        lift (fst (X ⊗ (A ⊗ B)) B ≫ fst _ _)
          (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _)) =
        k ≫ lift (𝟙 (X ⊗ A)) (K.inner f) ≫ (α_ X A B).hom := by
      ext <;> simp [k]
    calc _ = (lift (𝟙 (X ⊗ (A ⊗ B))) (k ≫ K.inner f) ≫
        lift (fst (X ⊗ (A ⊗ B)) B ≫ fst _ _)
          (lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _))) ≫ f := by
            simp only [G, Category.assoc, inner]
      _ = _ := by rw [h]; simp only [substituted, Category.assoc]
  -- the outer recursion
  have hout : K.dagger (k ≫ K.substituted f) =
      lift (𝟙 X) (K.outer f) ≫ K.substituted f := by
    have h := K.dinatural (snd X (A ⊗ B) ≫ fst A B) (K.substituted f)
    rw [lift_snd_assoc] at h
    exact h
  have hfix : lift (𝟙 X) (K.outer f) ≫ K.substituted f ≫ fst A B = K.outer f :=
    K.fixed (K.substituted f ≫ fst A B)
  rw [← hdiag, ← K.diagonal, hdiag, hin, hout]
  ext
  · rw [Category.assoc, hfix, lift_fst]
  · rw [Category.assoc, substituted_snd, lift_snd]

/-! ## The trace -/

/-- (34.2): `Tr^U(h) = π_Y h ∘ ⟨id_X, (π_U h)†⟩`. -/
def traceMap (U : D) (h : X ⊗ U ⟶ Y ⊗ U) : X ⟶ Y :=
  lift (𝟙 X) (K.dagger (h ≫ snd Y U)) ≫ h ≫ fst Y U

/-- The operator is recovered from its trace: `F† = Tr(Δ ∘ F)`. -/
theorem trace_diag (F : X ⊗ A ⟶ A) : K.traceMap A (F ≫ lift (𝟙 A) (𝟙 A)) = K.dagger F := by
  simp only [traceMap, Category.assoc, lift_fst, lift_snd, Category.comp_id]
  exact K.fixed F

theorem traceMap_tensor (f : (X ⊗ U) ⊗ V ⟶ (Y ⊗ U) ⊗ V) :
    K.traceMap (U ⊗ V) ((α_ X U V).inv ≫ f ≫ (α_ Y U V).hom) =
      K.traceMap U (K.traceMap V f) := by
  let g : X ⊗ (U ⊗ V) ⟶ U ⊗ V := ((α_ X U V).inv ≫ f ≫ (α_ Y U V).hom) ≫ snd Y (U ⊗ V)
  have hinner : K.inner g = K.dagger (f ≫ snd (Y ⊗ U) V) := by
    rw [inner]
    congr 1
    simp [g]
  have hsub : K.substituted g ≫ fst U V = K.traceMap V f ≫ snd Y U := by
    rw [substituted, hinner, traceMap]
    simp [g]
  have houter : K.outer g = K.dagger (K.traceMap V f ≫ snd Y U) := by rw [outer, hsub]
  have hb := K.bekic g
  rw [traceMap]
  change lift (𝟙 X) (K.dagger g) ≫ _ = _
  rw [hb, hinner, houter]
  conv_rhs => rw [traceMap]
  generalize K.dagger (K.traceMap V f ≫ snd Y U) = a
  have h : lift (𝟙 X) (lift a (lift (𝟙 X) a ≫ K.dagger (f ≫ snd (Y ⊗ U) V))) ≫ (α_ X U V).inv =
      lift (𝟙 X) a ≫ lift (𝟙 (X ⊗ U)) (K.dagger (f ≫ snd (Y ⊗ U) V)) := by
    ext <;> simp
  rw [traceMap]
  simp only [Category.assoc, associator_hom_fst]
  rw [← Category.assoc, h, Category.assoc]



/-- **A Conway operator determines a trace for the cartesian product** (34.2). -/
def trace [SymmetricCategory D] : SymmetricTrace D where
  trace U h := K.traceMap U h
  tighten_left {X X' Y U} g f := by
    have h : lift (𝟙 X') (g ≫ K.dagger (f ≫ snd Y U)) ≫ g ▷ U =
        g ≫ lift (𝟙 X) (K.dagger (f ≫ snd Y U)) := by ext <;> simp
    simp only [traceMap, Category.assoc]
    rw [K.param, ← Category.assoc, h, Category.assoc]
  tighten_right f h := by simp [traceMap]
  sliding {X Y U V} f g := by
    have h := K.dinatural (f ≫ snd Y V) (snd X V ≫ g)
    rw [lift_snd_assoc, Category.assoc] at h
    have h' : lift (fst X V) (snd X V ≫ g) = X ◁ g := by ext <;> simp
    rw [h', lift_snd_assoc] at h
    simp only [traceMap, Category.assoc, whiskerLeft_snd, whiskerLeft_fst]
    rw [h, ← Category.assoc (lift _ _) (X ◁ g), lift_whiskerLeft]
  vanishing_unit {X Y} f := by
    have h : lift (𝟙 X) (K.dagger (f ≫ snd Y (𝟙_ D))) = (ρ_ X).inv := by
      ext
      simp
    rw [traceMap, h, rightUnitor_hom]
  vanishing_tensor f := K.traceMap_tensor f
  superposing {X Y U} Z f := by
    have h₁ : ((α_ Z X U).hom ≫ Z ◁ f ≫ (α_ Z Y U).inv) ≫ snd (Z ⊗ Y) U =
        snd Z X ▷ U ≫ f ≫ snd Y U := by
      have h : (α_ Z X U).hom ≫ snd Z (X ⊗ U) = snd Z X ▷ U := by ext <;> simp
      simp only [Category.assoc, associator_inv_snd, whiskerLeft_snd_assoc]
      rw [← Category.assoc, h]
    rw [traceMap, h₁, K.param]
    ext
    · simp [traceMap]
    · have h₂ : lift (𝟙 (Z ⊗ X)) (snd Z X ≫ K.dagger (f ≫ snd Y U)) ≫ (α_ Z X U).hom ≫
          snd Z (X ⊗ U) = snd Z X ≫ lift (𝟙 X) (K.dagger (f ≫ snd Y U)) := by
        ext <;> simp
      simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc, whiskerLeft_snd,
        traceMap]
      rw [← Category.assoc (α_ Z X U).hom, ← Category.assoc, h₂, Category.assoc]
  yanking U := by
    have h : K.dagger ((β_ U U).hom ≫ snd U U) = 𝟙 U := by
      have k := K.fixed ((β_ U U).hom ≫ snd U U)
      rw [braiding_hom_snd, lift_fst] at k
      rw [braiding_hom_snd, ← k]
    rw [traceMap, h]
    simp

end ConwayOperator

end EffectiveDomainTheory
