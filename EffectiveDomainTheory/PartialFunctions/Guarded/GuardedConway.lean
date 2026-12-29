import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Guarded Conway operators and guarded traces (Theorem 34.19)

Let `D` be a cartesian category with a pointed endofunctor `p : 1 → ▷`. A guarded fixed-point
operator assigns to `F : X × ▷A → A` an arrow `F† : X → A` with `F† = F ⟨id, p F†⟩`. Here the
solutions are unique (`GuardedFixedPoints`).

* **The guarded Conway identities** of Milius and Litak follow from uniqueness: the parameter
  identity (`GuardedFixedPoints.param`), the composition identity
  (`GuardedFixedPoints.composition`), dinaturality (`GuardedFixedPoints.dinatural`), the
  double-dagger identity (`GuardedFixedPoints.diagonal`), the Bekić identity
  (`GuardedFixedPoints.bekic`) and uniformity (`GuardedFixedPoints.uniform`). Together:
  `GuardedConwayIdentities`, `GuardedFixedPoints.conway`.
* **The guarded cartesian trace** (`GuardedFixedPoints.trace`) is

    `Tr(f) = π_Y f ⟨id, p (π_U f)†⟩`   for `f : X × ▷U → Y × U`.

  It satisfies tightening, sliding, vanishing, superposing and the guarded form of yanking, in which
  the trace of the symmetry is the pointing (`GuardedTrace`). The operator is recovered from its
  trace as `F† = Tr(Δ F)` (`GuardedFixedPoints.trace_diag`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]

/-- The component `A → ▷A` of a pointing. -/
def pointing {L : D ⥤ D} (p : 𝟭 D ⟶ L) (A : D) : A ⟶ L.obj A := p.app A

omit [CartesianMonoidalCategory D] in
@[reassoc] theorem pointing_natural {L : D ⥤ D} (p : 𝟭 D ⟶ L) {A B : D} (f : A ⟶ B) :
    f ≫ pointing p B = pointing p A ≫ L.map f := p.naturality f

/-- The comparison `▷(A × B) → ▷A × ▷B`. -/
def laterComparison (L : D ⥤ D) (A B : D) : L.obj (A ⊗ B) ⟶ L.obj A ⊗ L.obj B :=
  lift (L.map (fst A B)) (L.map (snd A B))

/-- The pointing is compatible with products. -/
theorem lift_pointing_comparison {L : D ⥤ D} (p : 𝟭 D ⟶ L) {X A B : D} (a : X ⟶ A) (b : X ⟶ B) :
    (lift a b ≫ pointing p (A ⊗ B)) ≫ laterComparison L A B =
      lift (a ≫ pointing p A) (b ≫ pointing p B) := by
  rw [laterComparison, comp_lift, Category.assoc, Category.assoc, ← pointing_natural,
    ← pointing_natural, lift_fst_assoc, lift_snd_assoc]

/-- **Unique guarded fixed points** for a pointed endofunctor of a cartesian category. -/
structure GuardedFixedPoints (L : D ⥤ D) (p : 𝟭 D ⟶ L) where
  /-- `F ↦ F†`. -/
  dagger : ∀ {X A : D}, (X ⊗ L.obj A ⟶ A) → (X ⟶ A)
  /-- The fixed-point identity `F† = F ⟨id, p F†⟩`. -/
  fixed : ∀ {X A : D} (F : X ⊗ L.obj A ⟶ A), lift (𝟙 X) (dagger F ≫ pointing p A) ≫ F = dagger F
  /-- Solutions are unique. -/
  unique : ∀ {X A : D} (F : X ⊗ L.obj A ⟶ A) (g : X ⟶ A),
    lift (𝟙 X) (g ≫ pointing p A) ≫ F = g → g = dagger F

/-- **The guarded Conway identities** for an operation `F ↦ F†` on the guarded equations
`F : X × ▷A → A`. -/
structure GuardedConwayIdentities (L : D ⥤ D) (p : 𝟭 D ⟶ L)
    (dagger : ∀ {X A : D}, (X ⊗ L.obj A ⟶ A) → (X ⟶ A)) : Prop where
  /-- The fixed-point identity `F† = F ⟨id, p F†⟩`. -/
  fixed : ∀ {X A : D} (F : X ⊗ L.obj A ⟶ A), lift (𝟙 X) (dagger F ≫ pointing p A) ≫ F = dagger F
  /-- The parameter identity `(F (h × ▷A))† = F† h`. -/
  param : ∀ {X Y A : D} (h : Y ⟶ X) (F : X ⊗ L.obj A ⟶ A),
    dagger (h ▷ L.obj A ≫ F) = h ≫ dagger F
  /-- The composition identity `(g f)† = g (f (X × ▷g))†`. -/
  composition : ∀ {X A B : D} (f : X ⊗ L.obj A ⟶ B) (g : B ⟶ A),
    dagger (f ≫ g) = dagger (X ◁ L.map g ≫ f) ≫ g
  /-- Dinaturality `(g ⟨π, p f⟩)† = g ⟨id, p (f ⟨π, p g⟩)†⟩`. -/
  dinatural : ∀ {X A B : D} (f : X ⊗ L.obj A ⟶ B) (g : X ⊗ L.obj B ⟶ A),
    dagger (lift (fst X (L.obj A)) (f ≫ pointing p B) ≫ g) =
      lift (𝟙 X) (dagger (lift (fst X (L.obj B)) (g ≫ pointing p A) ≫ f) ≫ pointing p B) ≫ g
  /-- The double-dagger identity `(h†)† = (h (id × Δ))†`. -/
  diagonal : ∀ {X A : D} (h : (X ⊗ L.obj A) ⊗ L.obj A ⟶ A),
    dagger (dagger h) = dagger (lift (𝟙 (X ⊗ L.obj A)) (snd X (L.obj A)) ≫ h)
  /-- The Bekić identity: simultaneous guarded recursion is nested guarded recursion. -/
  bekic : ∀ {X A B : D} (f : (X ⊗ L.obj A) ⊗ L.obj B ⟶ A) (g : (X ⊗ L.obj A) ⊗ L.obj B ⟶ B),
    dagger (X ◁ laterComparison L A B ≫ (α_ X (L.obj A) (L.obj B)).inv ≫ lift f g) =
      lift (dagger (lift (𝟙 _) (dagger g ≫ pointing p B) ≫ f))
        (lift (𝟙 X) (dagger (lift (𝟙 _) (dagger g ≫ pointing p B) ≫ f) ≫ pointing p A) ≫
          dagger g)
  /-- Uniformity: a morphism of guarded equations maps solutions to solutions. -/
  uniform : ∀ {X A B : D} (F : X ⊗ L.obj A ⟶ A) (G : X ⊗ L.obj B ⟶ B) (k : A ⟶ B),
    F ≫ k = X ◁ L.map k ≫ G → dagger G = dagger F ≫ k

/-- **A guarded trace** for the cartesian product. The feedback variable is available in the next
step only. -/
structure GuardedTrace (L : D ⥤ D) (p : 𝟭 D ⟶ L) [BraidedCategory D] where
  /-- `Tr^U_{X,Y} : D(X × ▷U, Y × U) → D(X, Y)`. -/
  trace : ∀ {X Y : D} (U : D), (X ⊗ L.obj U ⟶ Y ⊗ U) → (X ⟶ Y)
  /-- Tightening in the domain. -/
  tighten_left : ∀ {X X' Y U : D} (g : X' ⟶ X) (f : X ⊗ L.obj U ⟶ Y ⊗ U),
    trace U (g ▷ L.obj U ≫ f) = g ≫ trace U f
  /-- Tightening in the codomain. -/
  tighten_right : ∀ {X Y Y' U : D} (f : X ⊗ L.obj U ⟶ Y ⊗ U) (h : Y ⟶ Y'),
    trace U (f ≫ h ▷ U) = trace U f ≫ h
  /-- Sliding: dinaturality in the feedback object. -/
  sliding : ∀ {X Y U V : D} (f : X ⊗ L.obj U ⟶ Y ⊗ V) (g : V ⟶ U),
    trace U (f ≫ Y ◁ g) = trace V (X ◁ L.map g ≫ f)
  /-- Vanishing for the unit. -/
  vanishing_unit : ∀ {X Y : D} (f : X ⊗ L.obj (𝟙_ D) ⟶ Y ⊗ 𝟙_ D),
    trace (𝟙_ D) f = (ρ_ X).inv ≫ X ◁ pointing p (𝟙_ D) ≫ f ≫ (ρ_ Y).hom
  /-- Vanishing for products. -/
  vanishing_tensor : ∀ {X Y U V : D} (f : (X ⊗ L.obj U) ⊗ L.obj V ⟶ (Y ⊗ U) ⊗ V),
    trace (U ⊗ V) (X ◁ laterComparison L U V ≫ (α_ X (L.obj U) (L.obj V)).inv ≫ f ≫
      (α_ Y U V).hom) = trace U (trace V f)
  /-- Superposing. -/
  superposing : ∀ {X Y U : D} (Z : D) (f : X ⊗ L.obj U ⟶ Y ⊗ U),
    trace U ((α_ Z X (L.obj U)).hom ≫ Z ◁ f ≫ (α_ Z Y U).inv) = Z ◁ trace U f
  /-- Guarded yanking: the trace of the symmetry is the pointing. -/
  yanking : ∀ U : D, trace U (β_ U (L.obj U)).hom = pointing p U

namespace GuardedFixedPoints

variable {L : D ⥤ D} {p : 𝟭 D ⟶ L} (K : GuardedFixedPoints L p)
variable {X X' Y Z A B U V : D}

/-! ## The guarded Conway identities -/

/-- **The parameter identity** `(F (h × ▷A))† = F† h`. -/
theorem param (h : Y ⟶ X) (F : X ⊗ L.obj A ⟶ A) :
    K.dagger (h ▷ L.obj A ≫ F) = h ≫ K.dagger F := by
  refine (K.unique _ _ ?_).symm
  have e : lift (𝟙 Y) ((h ≫ K.dagger F) ≫ pointing p A) ≫ h ▷ L.obj A =
      h ≫ lift (𝟙 X) (K.dagger F ≫ pointing p A) := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Category.assoc, e, Category.assoc, K.fixed]

/-- **The composition identity** `(g f)† = g (f (X × ▷g))†`. -/
theorem composition (f : X ⊗ L.obj A ⟶ B) (g : B ⟶ A) :
    K.dagger (f ≫ g) = K.dagger (X ◁ L.map g ≫ f) ≫ g := by
  refine (K.unique _ _ ?_).symm
  have h := K.fixed (X ◁ L.map g ≫ f)
  rw [← Category.assoc, lift_whiskerLeft, Category.assoc, ← pointing_natural,
    ← Category.assoc] at h
  rw [← Category.assoc, h]

/-- **Dinaturality** `(g ⟨π, p f⟩)† = g ⟨id, p (f ⟨π, p g⟩)†⟩`. -/
theorem dinatural (f : X ⊗ L.obj A ⟶ B) (g : X ⊗ L.obj B ⟶ A) :
    K.dagger (lift (fst X (L.obj A)) (f ≫ pointing p B) ≫ g) =
      lift (𝟙 X) (K.dagger (lift (fst X (L.obj B)) (g ≫ pointing p A) ≫ f) ≫ pointing p B) ≫
        g := by
  refine (K.unique _ _ ?_).symm
  have h := K.fixed (lift (fst X (L.obj B)) (g ≫ pointing p A) ≫ f)
  rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc _ g] at h
  rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc _ f, h]

/-- **The double-dagger identity** `(h†)† = (h (id × Δ))†`. -/
theorem diagonal (h : (X ⊗ L.obj A) ⊗ L.obj A ⟶ A) :
    K.dagger (K.dagger h) = K.dagger (lift (𝟙 (X ⊗ L.obj A)) (snd X (L.obj A)) ≫ h) := by
  refine K.unique _ _ ?_
  have h₁ := K.fixed (K.dagger h)
  have h₂ := congrArg (fun t => lift (𝟙 X) (K.dagger (K.dagger h) ≫ pointing p A) ≫ t) (K.fixed h)
  rw [h₁, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc _ (K.dagger h), h₁] at h₂
  rw [← Category.assoc, comp_lift, Category.comp_id, lift_snd, h₂]

/-- **The Bekić identity**: simultaneous guarded recursion is nested guarded recursion. -/
theorem bekic (f : (X ⊗ L.obj A) ⊗ L.obj B ⟶ A) (g : (X ⊗ L.obj A) ⊗ L.obj B ⟶ B) :
    K.dagger (X ◁ laterComparison L A B ≫ (α_ X (L.obj A) (L.obj B)).inv ≫ lift f g) =
      lift (K.dagger (lift (𝟙 _) (K.dagger g ≫ pointing p B) ≫ f))
        (lift (𝟙 X) (K.dagger (lift (𝟙 _) (K.dagger g ≫ pointing p B) ≫ f) ≫ pointing p A) ≫
          K.dagger g) := by
  have ha := K.fixed (lift (𝟙 _) (K.dagger g ≫ pointing p B) ≫ f)
  generalize K.dagger (lift (𝟙 _) (K.dagger g ≫ pointing p B) ≫ f) = a at ha ⊢
  have hg := congrArg (fun t => lift (𝟙 X) (a ≫ pointing p A) ≫ t) (K.fixed g)
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc _ (K.dagger g)] at hg
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc _ (K.dagger g)] at ha
  generalize lift (𝟙 X) (a ≫ pointing p A) ≫ K.dagger g = b at ha hg ⊢
  refine (K.unique _ _ ?_).symm
  have e : lift (𝟙 X) (lift (a ≫ pointing p A) (b ≫ pointing p B)) ≫
      (α_ X (L.obj A) (L.obj B)).inv = lift (lift (𝟙 X) (a ≫ pointing p A)) (b ≫ pointing p B) :=
    lift_lift_associator_inv _ _ _
  rw [← Category.assoc, lift_whiskerLeft, lift_pointing_comparison, ← Category.assoc, e, comp_lift,
    ha, hg]

/-- **Uniformity**: a morphism of guarded equations maps solutions to solutions. -/
theorem uniform (F : X ⊗ L.obj A ⟶ A) (G : X ⊗ L.obj B ⟶ B) (k : A ⟶ B)
    (h : F ≫ k = X ◁ L.map k ≫ G) : K.dagger G = K.dagger F ≫ k := by
  refine (K.unique _ _ ?_).symm
  have e : lift (𝟙 X) ((K.dagger F ≫ k) ≫ pointing p B) =
      lift (𝟙 X) (K.dagger F ≫ pointing p A) ≫ X ◁ L.map k := by
    rw [lift_whiskerLeft, Category.assoc, pointing_natural, Category.assoc]
  rw [e, Category.assoc, ← h, ← Category.assoc, K.fixed]

/-- **The guarded Conway identities hold for the unique solutions.** -/
theorem conway : GuardedConwayIdentities L p K.dagger where
  fixed := K.fixed
  param := K.param
  composition := K.composition
  dinatural := K.dinatural
  diagonal := K.diagonal
  bekic := K.bekic
  uniform := K.uniform

/-! ## The guarded trace -/

/-- `Tr(f) = π_Y f ⟨id, p (π_U f)†⟩`. -/
def traceMap (U : D) (f : X ⊗ L.obj U ⟶ Y ⊗ U) : X ⟶ Y :=
  lift (𝟙 X) (K.dagger (f ≫ snd Y U) ≫ pointing p U) ≫ f ≫ fst Y U

/-- The trace and the feedback value satisfy the simultaneous equation. -/
theorem traceMap_spec (f : X ⊗ L.obj U ⟶ Y ⊗ U) :
    lift (𝟙 X) (K.dagger (f ≫ snd Y U) ≫ pointing p U) ≫ f =
      lift (K.traceMap U f) (K.dagger (f ≫ snd Y U)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, traceMap, Category.assoc]
  · rw [lift_snd, Category.assoc, K.fixed]

/-- The trace is the only output of a guarded feedback equation. -/
theorem traceMap_eq {f : X ⊗ L.obj U ⟶ Y ⊗ U} {u : X ⟶ U} {v : X ⟶ Y}
    (h : lift (𝟙 X) (u ≫ pointing p U) ≫ f = lift v u) : K.traceMap U f = v := by
  have hu : u = K.dagger (f ≫ snd Y U) :=
    K.unique _ _ (by rw [← Category.assoc, h, lift_snd])
  rw [traceMap, ← hu, ← Category.assoc, h, lift_fst]

/-- The fixed-point operator is recovered from the trace: `F† = Tr(Δ F)`. -/
theorem trace_diag (F : X ⊗ L.obj A ⟶ A) :
    K.traceMap A (F ≫ lift (𝟙 A) (𝟙 A)) = K.dagger F :=
  K.traceMap_eq (u := K.dagger F) (by
    rw [← Category.assoc, K.fixed, comp_lift, Category.comp_id])

/-- **The guarded cartesian trace of unique guarded fixed points.** -/
def trace [BraidedCategory D] : GuardedTrace L p where
  trace U f := K.traceMap U f
  tighten_left {X X' Y U} g f := by
    refine K.traceMap_eq (u := g ≫ K.dagger (f ≫ snd Y U)) ?_
    have e : lift (𝟙 X') ((g ≫ K.dagger (f ≫ snd Y U)) ≫ pointing p U) ≫ g ▷ L.obj U =
        g ≫ lift (𝟙 X) (K.dagger (f ≫ snd Y U) ≫ pointing p U) := by
      rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← Category.assoc, e, Category.assoc, K.traceMap_spec, comp_lift]
  tighten_right {X Y Y' U} f h := by
    refine K.traceMap_eq (u := K.dagger (f ≫ snd Y U)) ?_
    rw [← Category.assoc, K.traceMap_spec, lift_whiskerRight]
  sliding {X Y U V} f g := by
    refine K.traceMap_eq (u := K.dagger ((X ◁ L.map g ≫ f) ≫ snd Y V) ≫ g) ?_
    have h := K.traceMap_spec (X ◁ L.map g ≫ f)
    rw [← Category.assoc, lift_whiskerLeft, Category.assoc, ← pointing_natural,
      ← Category.assoc (K.dagger _)] at h
    rw [← Category.assoc, h, lift_whiskerLeft]
  vanishing_unit {X Y} f := by
    have unit_inv : (ρ_ X).inv = lift (𝟙 X) (toUnit X) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [rightUnitor_inv_fst, lift_fst])
        (toUnit_unique _ _)
    refine K.traceMap_eq (u := toUnit X) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← Category.assoc (ρ_ X).inv, unit_inv, lift_whiskerLeft, rightUnitor_hom,
        Category.assoc]
    · exact toUnit_unique _ _
  vanishing_tensor {X Y U V} f := by
    have h₁ := K.traceMap_spec (K.traceMap V f)
    have h₂ := congrArg (fun t => lift (𝟙 X)
      (K.dagger (K.traceMap V f ≫ snd Y U) ≫ pointing p U) ≫ t) (K.traceMap_spec f)
    rw [comp_lift, h₁, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc _
      (K.dagger (f ≫ snd (Y ⊗ U) V))] at h₂
    refine K.traceMap_eq (u := lift (K.dagger (K.traceMap V f ≫ snd Y U))
      (lift (𝟙 X) (K.dagger (K.traceMap V f ≫ snd Y U) ≫ pointing p U) ≫
        K.dagger (f ≫ snd (Y ⊗ U) V))) ?_
    rw [← Category.assoc, lift_whiskerLeft, lift_pointing_comparison, ← Category.assoc,
      lift_lift_associator_inv, ← Category.assoc, h₂, lift_lift_associator_hom]
  superposing {X Y U} Z f := by
    refine K.traceMap_eq (u := snd Z X ≫ K.dagger (f ≫ snd Y U)) ?_
    have e : lift (𝟙 (Z ⊗ X)) ((snd Z X ≫ K.dagger (f ≫ snd Y U)) ≫ pointing p U) ≫
        (α_ Z X (L.obj U)).hom = lift (fst Z X)
          (snd Z X ≫ lift (𝟙 X) (K.dagger (f ≫ snd Y U) ≫ pointing p U)) := by
      rw [← lift_fst_snd, lift_lift_associator_hom, comp_lift, Category.comp_id, Category.assoc]
    rw [← Category.assoc, e, ← Category.assoc, lift_whiskerLeft, Category.assoc, K.traceMap_spec,
      comp_lift, lift_lift_associator_inv]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerLeft_fst]
    · rw [lift_snd, whiskerLeft_snd]
  yanking U := by
    refine K.traceMap_eq (u := 𝟙 U) ?_
    rw [Category.id_comp, lift_braiding_hom]

@[simp] theorem trace_trace [BraidedCategory D] (f : X ⊗ L.obj U ⟶ Y ⊗ U) :
    K.trace.trace U f = K.traceMap U f := rfl

/-- **Uniformity of the guarded trace.** -/
theorem traceMap_uniform (f : X ⊗ L.obj U ⟶ Y ⊗ U) (g : X ⊗ L.obj V ⟶ Y ⊗ V) (k : U ⟶ V)
    (h : f ≫ Y ◁ k = X ◁ L.map k ≫ g) : K.traceMap V g = K.traceMap U f := by
  refine K.traceMap_eq (u := K.dagger (f ≫ snd Y U) ≫ k) ?_
  have e : lift (𝟙 X) ((K.dagger (f ≫ snd Y U) ≫ k) ≫ pointing p V) =
      lift (𝟙 X) (K.dagger (f ≫ snd Y U) ≫ pointing p U) ≫ X ◁ L.map k := by
    rw [lift_whiskerLeft, Category.assoc, pointing_natural, Category.assoc]
  rw [e, Category.assoc, ← h, ← Category.assoc, K.traceMap_spec, lift_whiskerLeft]

end GuardedFixedPoints

end EffectiveDomainTheory
