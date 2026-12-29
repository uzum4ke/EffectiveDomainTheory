import EffectiveDomainTheory.PartialFunctions.Guarded.StagedIdeals

/-!
# The monad `J^st` (Lemma 34.20)

* **Lifting a monad along a faithful functor** (`MonadLift`). The laws of the lifted monad are those
  of the given one.
* The monad structure of `J` over `N × X` commutes with the restrictions `J(r_{mn})`
  (`InverseDiagram.idealRes_map`, `InverseDiagram.idealRes_unit`, `InverseDiagram.idealRes_multOf`):
  this is naturality of the unit and the multiplication.
* **`J^st` is a monad** on diagrams of internal posets (`InverseDiagram.stagedMonad`), formed
  stagewise from `J`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

/-! ## Lifting a monad along a faithful functor -/

section Lift

universe w₁ w₂ w₃ w₄

variable {𝒜 : Type w₁} [Category.{w₂} 𝒜] {ℬ : Type w₃} [Category.{w₄} ℬ]

/-- **The data of a lift** of the monad `T` along `Φ`: objects, maps, units and multiplications in
`𝒜` which are those of `T` under `Φ`. -/
structure MonadLift (Φ : 𝒜 ⥤ ℬ) (T : Monad ℬ) where
  /-- The lifted functor on objects. -/
  obj : 𝒜 → 𝒜
  /-- Under `Φ` it is `T`. -/
  iso (P : 𝒜) : Φ.obj (obj P) ≅ T.obj (Φ.obj P)
  /-- The lifted functor on morphisms. -/
  map {P Q : 𝒜} (f : P ⟶ Q) : obj P ⟶ obj Q
  /-- The lifted unit. -/
  unit (P : 𝒜) : P ⟶ obj P
  /-- The lifted multiplication. -/
  mult (P : 𝒜) : obj (obj P) ⟶ obj P
  map_spec {P Q : 𝒜} (f : P ⟶ Q) :
    Φ.map (map f) = (iso P).hom ≫ T.map (Φ.map f) ≫ (iso Q).inv
  unit_spec (P : 𝒜) : Φ.map (unit P) = T.η.app (Φ.obj P) ≫ (iso P).inv
  mult_spec (P : 𝒜) : Φ.map (mult P) =
    (iso (obj P)).hom ≫ T.map (iso P).hom ≫ T.μ.app (Φ.obj P) ≫ (iso P).inv

namespace MonadLift

variable {Φ : 𝒜 ⥤ ℬ} {T : Monad ℬ} (L : MonadLift Φ T) [Φ.Faithful]

/-- The lifted functor. -/
def functor : 𝒜 ⥤ 𝒜 where
  obj := L.obj
  map := L.map
  map_id P := Φ.map_injective (by
    rw [L.map_spec, Φ.map_id, T.map_id, Category.id_comp, Iso.hom_inv_id, Φ.map_id])
  map_comp f g := Φ.map_injective (by
    rw [L.map_spec, Φ.map_comp, T.map_comp, Φ.map_comp, L.map_spec, L.map_spec]
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

theorem unit_natural {P Q : 𝒜} (f : P ⟶ Q) : f ≫ L.unit Q = L.unit P ≫ L.map f := by
  apply Φ.map_injective
  have h := T.η.naturality (Φ.map f)
  dsimp only [Functor.id_obj, Functor.id_map] at h
  rw [Φ.map_comp, Φ.map_comp, L.unit_spec, L.unit_spec, L.map_spec, ← Category.assoc, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem mult_natural {P Q : 𝒜} (f : P ⟶ Q) :
    L.map (L.map f) ≫ L.mult Q = L.mult P ≫ L.map f := by
  apply Φ.map_injective
  have h := T.μ.naturality (Φ.map f)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h
  rw [Φ.map_comp, Φ.map_comp, L.mult_spec, L.mult_spec, L.map_spec (L.map f), L.map_spec f,
    T.map_comp, T.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← T.map_comp_assoc (L.iso Q).inv, Iso.inv_hom_id, T.map_id, Category.id_comp,
    reassoc_of% h]

theorem mult_assoc (P : 𝒜) : L.map (L.mult P) ≫ L.mult P = L.mult (L.obj P) ≫ L.mult P := by
  apply Φ.map_injective
  have h := T.assoc (Φ.obj P)
  have h' := T.μ.naturality (L.iso P).hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at h'
  rw [Φ.map_comp, Φ.map_comp, L.map_spec, L.mult_spec (L.obj P), L.mult_spec P]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, T.map_comp]
  rw [← T.map_comp_assoc (L.iso P).inv, Iso.inv_hom_id, T.map_id, Category.id_comp,
    reassoc_of% h, ← reassoc_of% h']

theorem unit_mult (P : 𝒜) : L.unit (L.obj P) ≫ L.mult P = 𝟙 (L.obj P) := by
  apply Φ.map_injective
  have h := T.η.naturality (L.iso P).hom
  dsimp only [Functor.id_obj, Functor.id_map] at h
  rw [Φ.map_comp, L.unit_spec, L.mult_spec, Φ.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h, T.left_unit_assoc, Iso.hom_inv_id]

theorem map_unit_mult (P : 𝒜) : L.map (L.unit P) ≫ L.mult P = 𝟙 (L.obj P) := by
  apply Φ.map_injective
  rw [Φ.map_comp, L.map_spec, L.unit_spec, L.mult_spec, Φ.map_id, T.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← T.map_comp_assoc (L.iso P).inv, Iso.inv_hom_id, T.map_id, Category.id_comp,
    T.right_unit_assoc, Iso.hom_inv_id]

/-- **The lifted monad.** Its laws are those of `T`, since `Φ` is faithful. -/
def monad : Monad 𝒜 where
  toFunctor := L.functor
  η := { app := L.unit, naturality := fun _ _ f => L.unit_natural f }
  μ := { app := L.mult, naturality := fun _ _ f => L.mult_natural f }
  assoc := L.mult_assoc
  left_unit := L.unit_mult
  right_unit := L.map_unit_mult

@[simp] theorem monad_obj (P : 𝒜) : L.monad.obj P = L.obj P := rfl
@[simp] theorem monad_map {P Q : 𝒜} (f : P ⟶ Q) : L.monad.map f = L.map f := rfl
@[simp] theorem monad_η (P : 𝒜) : L.monad.η.app P = L.unit P := rfl
@[simp] theorem monad_μ (P : 𝒜) : L.monad.μ.app P = L.mult P := rfl

omit [Φ.Faithful] in
theorem algebra_assoc {P : 𝒜} (a : L.obj P ⟶ P) (h : L.mult P ≫ a = L.map a ≫ a) :
    T.μ.app (Φ.obj P) ≫ (L.iso P).inv ≫ Φ.map a =
      T.map ((L.iso P).inv ≫ Φ.map a) ≫ (L.iso P).inv ≫ Φ.map a := by
  have h' := congrArg Φ.map h
  rw [Φ.map_comp, Φ.map_comp, L.mult_spec, L.map_spec] at h'
  simp only [Category.assoc, Iso.cancel_iso_hom_left] at h'
  rw [T.map_comp, Category.assoc, ← h', ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id,
    Category.id_comp]

/-- The algebra of `T` underlying an algebra of the lifted monad. -/
def algebraObj (X : L.monad.Algebra) : T.Algebra where
  A := Φ.obj X.A
  a := (L.iso X.A).inv ≫ Φ.map X.a
  unit := by
    have h : L.unit X.A ≫ X.a = 𝟙 X.A := X.unit
    rw [← Category.assoc, ← L.unit_spec, ← Φ.map_comp, h, Φ.map_id]
  assoc := L.algebra_assoc X.a X.assoc

/-- The morphism of `T`-algebras underlying one of the lifted monad. -/
def algebraMap {X Y : L.monad.Algebra} (f : X ⟶ Y) : L.algebraObj X ⟶ L.algebraObj Y where
  f := Φ.map f.f
  h := by
    have h : L.map f.f ≫ Y.a = X.a ≫ f.f := f.h
    have h' := congrArg Φ.map h
    rw [Φ.map_comp, Φ.map_comp, L.map_spec] at h'
    change T.map (Φ.map f.f) ≫ (L.iso Y.A).inv ≫ Φ.map Y.a =
      ((L.iso X.A).inv ≫ Φ.map X.a) ≫ Φ.map f.f
    rw [Category.assoc, ← h']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- An algebra of `T` on an object of the form `Φ P`, whose structure map comes from `𝒜`, is an
algebra of the lifted monad. -/
def algebraOf {P : 𝒜} {X : T.Algebra} (θ : Φ.obj P ≅ X.A) (a : L.obj P ⟶ P)
    (ha : Φ.map a = (L.iso P).hom ≫ T.map θ.hom ≫ X.a ≫ θ.inv) : L.monad.Algebra where
  A := P
  a := a
  unit := by
    change L.unit P ≫ a = 𝟙 P
    apply Φ.map_injective
    have h := T.η.naturality θ.hom
    dsimp only [Functor.id_obj, Functor.id_map] at h
    rw [Φ.map_comp, L.unit_spec, ha, Φ.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% h, reassoc_of% X.unit, Iso.hom_inv_id]
  assoc := by
    change L.mult P ≫ a = L.map a ≫ a
    apply Φ.map_injective
    have h := T.μ.naturality θ.hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    have h' := X.assoc
    rw [Φ.map_comp, Φ.map_comp, L.mult_spec, L.map_spec, ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, T.map_comp]
    rw [← T.map_comp_assoc θ.inv, Iso.inv_hom_id, T.map_id, Category.id_comp, ← reassoc_of% h,
      reassoc_of% h']

/-- A morphism of `𝒜` between algebras which is a morphism of `T`-algebras under `Φ` is a morphism
of algebras of the lifted monad. -/
def algebraHomOf {X Y : L.monad.Algebra} (f : X.A ⟶ Y.A) (g : L.algebraObj X ⟶ L.algebraObj Y)
    (h : Φ.map f = g.f) : X ⟶ Y where
  f := f
  h := by
    change L.map f ≫ Y.a = X.a ≫ f
    apply Φ.map_injective
    have k : T.map g.f ≫ (L.iso Y.A).inv ≫ Φ.map Y.a =
        ((L.iso X.A).inv ≫ Φ.map X.a) ≫ g.f := g.h
    rw [Φ.map_comp, Φ.map_comp, L.map_spec, h, Category.assoc, Category.assoc, k]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end MonadLift

end Lift

/-! ## The operations of `J` and restriction -/

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C} (σ : Subobject Ω)

namespace InverseDiagram

variable {P Q : OmegaCat (truthRepresentation X 𝒩 ρ)}

/-- The lower image of ideals, on total objects. -/
abbrev mapTotal (f : P ⟶ Q) : (idealFamily σ P).left ⟶ (idealFamily σ Q).left :=
  ((JSigma ρ σ (𝒩.N ⊗ X)).map (fibresMap f)).arrow.left

variable (P) in
/-- The principal ideals, on total objects. -/
abbrev unitTotal : P.carrier.total ⟶ (idealFamily σ P).left :=
  ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P)).arrow.left

/-- The union of ideals on total objects, for a diagram `Q` whose posets are the `J(Pₙ)`. -/
def multOf (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P)) :
    (idealFamily σ Q).left ⟶ (idealFamily σ P).left :=
  ((JSigma ρ σ (𝒩.N ⊗ X)).map θ.hom ≫ (JSigma ρ σ (𝒩.N ⊗ X)).mult (fibres P)).arrow.left

variable (P) in
/-- The union of ideals, on total objects. -/
abbrev multTotal : (idealFamily σ (stagedIdeals σ P)).left ⟶ (idealFamily σ P).left :=
  multOf σ (stagedIdealsIso σ P)

variable {σ}

theorem mapTotal_over (f : P ⟶ Q) (I : T ⟶ (idealFamily σ P).left) :
    (I ≫ mapTotal σ f) ≫ (idealFamily σ Q).hom = I ≫ (idealFamily σ P).hom := by
  rw [Category.assoc]
  exact congrArg (I ≫ ·) (Over.w ((JSigma ρ σ (𝒩.N ⊗ X)).map (fibresMap f)).arrow)

theorem unitTotal_over (a : T ⟶ P.carrier.total) : (a ≫ unitTotal σ P) ≫ (idealFamily σ P).hom =
    a ≫ lift P.carrier.stage P.carrier.base := by
  rw [Category.assoc]
  exact congrArg (a ≫ ·) (Over.w ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P)).arrow)

theorem multOf_over (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P))
    (I : T ⟶ (idealFamily σ Q).left) :
    (I ≫ multOf σ θ) ≫ (idealFamily σ P).hom = I ≫ (idealFamily σ Q).hom := by
  rw [Category.assoc]
  exact congrArg (I ≫ ·) (Over.w ((JSigma ρ σ (𝒩.N ⊗ X)).map θ.hom ≫
    (JSigma ρ σ (𝒩.N ⊗ X)).mult (fibres P)).arrow)

/-- `b ∈ J(f)(I)` when `b ≤ f(a)` for some `a ∈ I`. -/
theorem inIdeal_map (f : P ⟶ Q) (I : T ⟶ (idealFamily σ P).left) (b : T ⟶ Q.carrier.total) :
    InIdeal b (I ≫ mapTotal σ f) ↔ Locally T (fun S e => ∃ a : S ⟶ P.carrier.total,
      InIdeal a (e ≫ I) ∧ Below Q (e ≫ b) (a ≫ f.arrow.arrow)) := by
  let W : Over (𝒩.N ⊗ X) := Over.mk (I ≫ (idealFamily σ P).hom)
  let K : W ⟶ idealFamily σ Q :=
    Slice.over I ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).map (fibresMap f)).arrow
  have key : ∀ w : b ≫ lift Q.carrier.stage Q.carrier.base = I ≫ (idealFamily σ P).hom,
      InIdeal b (I ≫ mapTotal σ f) ↔ Locally T (fun S e => ∃ a : S ⟶ P.carrier.total,
        InIdeal a (e ≫ I) ∧ Below Q (e ≫ b) (a ≫ f.arrow.arrow)) := by
    intro w
    refine (inIdeal_iff (asFamily (A := Q.carrier) b _ w) K).trans ?_
    refine ((JSigma ρ σ _).mem_map _ _ _).trans (Iff.trans ?_ (Slice.locally_left (W := W)))
    constructor
    · refine fun h => h.map fun V e ⟨a, ha, hab⟩ => ⟨a.left, ?_, ?_⟩
      · exact (inIdeal_iff a (e ≫ Slice.over I)).mpr ha
      · exact (fibres_relates Q _ _).mp hab
    · refine fun h => h.map fun V e ⟨a, ha, hab⟩ => ?_
      have wa : a ≫ lift P.carrier.stage P.carrier.base = V.hom := by
        rw [ha.1, Category.assoc]
        exact Over.w e
      let a' : V ⟶ family P.carrier := Over.homMk a wa
      exact ⟨a', (inIdeal_iff a' (e ≫ Slice.over I)).mp ha, (fibres_relates Q _ _).mpr hab⟩
  constructor
  · intro h
    exact (key (h.1.trans (mapTotal_over f I))).mp h
  · intro h
    refine (key ?_).mpr h
    obtain ⟨S, e, he, a, ha, hab⟩ := h
    have w := ha.1
    have w' : (e ≫ b) ≫ lift Q.carrier.stage Q.carrier.base =
        a ≫ lift P.carrier.stage P.carrier.base := by
      rw [comp_lift, hab.stage, hab.base, stage_comp, base_comp, ← comp_lift]
    rw [← cancel_epi e, ← Category.assoc, w', w, Category.assoc]

/-- `b ∈ ↓a` when `b ≤ a`. -/
theorem inIdeal_unit (a b : T ⟶ P.carrier.total) :
    InIdeal b (a ≫ unitTotal σ P) ↔ Below P b a := by
  let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
  let a' := asFamily (A := P.carrier) a w rfl
  have key : ∀ h : b ≫ lift P.carrier.stage P.carrier.base = w,
      InIdeal b (a ≫ unitTotal σ P) ↔ Below P b a := by
    intro h
    refine (inIdeal_iff (asFamily (A := P.carrier) b w h)
      (a' ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P)).arrow)).trans ?_
    exact ((JSigma ρ σ _).mem_unit (fibres P) _ _).trans (fibres_relates P _ _)
  constructor
  · intro h
    exact (key (h.1.trans (unitTotal_over a))).mp h
  · intro h
    exact (key (family_eq h.stage.symm h.base.symm)).mpr h

section Union

variable (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P))

/-- The ideal of `P` given by an element of `Q`. -/
abbrev idealOf (I : T ⟶ Q.carrier.total) : T ⟶ (idealFamily σ P).left := I ≫ θ.hom.arrow.left

theorem idealOf_over (I : T ⟶ Q.carrier.total) : idealOf θ I ≫ (idealFamily σ P).hom =
    I ≫ lift Q.carrier.stage Q.carrier.base := by
  rw [Category.assoc]
  exact congrArg (I ≫ ·) (Over.w θ.hom.arrow)

theorem exists_idealOf (I : T ⟶ (idealFamily σ P).left) :
    ∃ I₀ : T ⟶ Q.carrier.total, idealOf θ I₀ = I := by
  have h : θ.inv.arrow ≫ θ.hom.arrow = 𝟙 _ := by
    rw [← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id]
  refine ⟨I ≫ θ.inv.arrow.left, (Category.assoc _ _ _).trans ?_⟩
  exact (congrArg (I ≫ ·) (congrArg CommaMorphism.left h)).trans (Category.comp_id _)

/-- The order of `Q` is inclusion of ideals. -/
theorem idealOf_mono {I K : T ⟶ Q.carrier.total} (h : Below Q I K) {a : T ⟶ P.carrier.total}
    (ha : InIdeal a (idealOf θ I)) : InIdeal a (idealOf θ K) := by
  let w : T ⟶ 𝒩.N ⊗ X := I ≫ lift Q.carrier.stage Q.carrier.base
  let I₀ := asFamily (A := Q.carrier) I w rfl
  let K₀ := asFamily (A := Q.carrier) K w (family_eq h.stage h.base)
  let a₀ := asFamily (A := P.carrier) a w (ha.1.trans (idealOf_over θ I))
  have h₁ := θ.hom.map_rel ((fibres_relates Q I₀ K₀).mpr h)
  exact (inIdeal_iff a₀ (K₀ ≫ θ.hom.arrow)).mpr ((JSigma ρ σ _).mem_mono h₁
    ((inIdeal_iff a₀ (I₀ ≫ θ.hom.arrow)).mp ha))

theorem inIdeal_multOf_family {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family P.carrier)
    (K : W ⟶ idealFamily σ Q) : InIdeal a.left (K.left ≫ multOf σ θ) ↔
      Locally W.left (fun S e => ∃ I : S ⟶ Q.carrier.total,
        InIdeal I (e ≫ K.left) ∧ InIdeal (e ≫ a.left) (idealOf θ I)) := by
  have h₁ : InIdeal a.left (K.left ≫ multOf σ θ) ↔ (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres P) a
      ((K ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).map θ.hom).arrow) ≫
        ((JSigma ρ σ (𝒩.N ⊗ X)).mult (fibres P)).arrow) := by
    rw [← inIdeal_iff]
    exact iff_of_eq (congrArg (InIdeal a.left) (Category.assoc _ _ _).symm)
  refine h₁.trans (((JSigma ρ σ _).mem_mult _ _ _).trans
    (Iff.trans ?_ (Slice.locally_left (W := W))))
  constructor
  · refine fun h => h.bind fun V e ⟨I, hI, ha⟩ => ?_
    rw [← Category.assoc, (JSigma ρ σ _).mem_map] at hI
    refine hI.map fun U d ⟨I₁, hI₁, hle⟩ => ⟨I₁.left, ?_, ?_⟩
    · have k := (inIdeal_iff I₁ (d ≫ e ≫ K)).mpr hI₁
      exact (congrArg (InIdeal I₁.left) (Category.assoc d.left e.left K.left).symm).mp k
    · have k := (JSigma ρ σ _).mem_mono hle ((JSigma ρ σ _).mem_reindex ha d)
      have k' := (inIdeal_iff (d ≫ e ≫ a) (I₁ ≫ θ.hom.arrow)).mpr k
      exact (congrArg (InIdeal · (idealOf θ I₁.left))
        (Category.assoc d.left e.left a.left).symm).mp k'
  · refine fun h => h.map fun V e ⟨I, hI, ha⟩ => ?_
    have wI : I ≫ (family Q.carrier).hom = V.hom := by
      exact (hI.1 : I ≫ lift Q.carrier.stage Q.carrier.base = _).trans (Over.w (e ≫ K))
    obtain ⟨I₀, hI₀⟩ : ∃ I₀ : V ⟶ family Q.carrier, I₀.left = I := ⟨Over.homMk I wI, rfl⟩
    subst hI₀
    have h₁ : (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres Q) I₀ (e ≫ K) := (inIdeal_iff I₀ (e ≫ K)).mp hI
    have h₂ := (JSigma ρ σ (𝒩.N ⊗ X)).mem_map_of_mem θ.hom h₁
    rw [Category.assoc] at h₂
    exact ⟨I₀ ≫ θ.hom.arrow, h₂, (inIdeal_iff (e ≫ a) (I₀ ≫ θ.hom.arrow)).mp ha⟩

/-- `a ∈ ⋃K` when `a ∈ I` for some `I ∈ K`. -/
theorem inIdeal_multOf (K : T ⟶ (idealFamily σ Q).left) (a : T ⟶ P.carrier.total) :
    InIdeal a (K ≫ multOf σ θ) ↔ Locally T (fun S e => ∃ I : S ⟶ Q.carrier.total,
      InIdeal I (e ≫ K) ∧ InIdeal (e ≫ a) (idealOf θ I)) := by
  have key : ∀ w : a ≫ lift P.carrier.stage P.carrier.base = K ≫ (idealFamily σ Q).hom,
      InIdeal a (K ≫ multOf σ θ) ↔ Locally T (fun S e => ∃ I : S ⟶ Q.carrier.total,
        InIdeal I (e ≫ K) ∧ InIdeal (e ≫ a) (idealOf θ I)) := fun w =>
    inIdeal_multOf_family θ (asFamily (A := P.carrier) a _ w) (Slice.over K)
  constructor
  · intro h
    exact (key (h.1.trans (multOf_over θ K))).mp h
  · intro h
    refine (key ?_).mpr h
    obtain ⟨S, e, he, I, hI, ha⟩ := h
    rw [← cancel_epi e, ← Category.assoc, ha.1, idealOf_over, hI.1, Category.assoc]

end Union

section Restriction

variable {m : T ⟶ 𝒩.N}

/-- **The lower image commutes with restriction.** -/
theorem idealRes_map (f : P ⟶ Q) {I I' : T ⟶ (idealFamily σ P).left} (h : IdealRes I m I') :
    IdealRes (I ≫ mapTotal σ f) m (I' ≫ mapTotal σ f) := by
  have hs : ∀ J : T ⟶ (idealFamily σ P).left,
      (J ≫ mapTotal σ f) ≫ idealStage σ Q = J ≫ idealStage σ P := fun J => by
    rw [← Category.assoc, mapTotal_over, Category.assoc]
  have hb : ∀ J : T ⟶ (idealFamily σ P).left,
      (J ≫ mapTotal σ f) ≫ idealBase σ Q = J ≫ idealBase σ P := fun J => by
    rw [← Category.assoc, mapTotal_over, Category.assoc]
  refine ⟨by rw [hs]; exact h.le, by rw [hs, h.stage], by rw [hb, hb, h.base],
    fun S e b b' hb hr => ?_, fun S e b hb => ?_⟩
  · rw [← Category.assoc, inIdeal_map] at hb ⊢
    refine hb.map fun U d ⟨a, ha, hba⟩ => ?_
    obtain ⟨a', ha'⟩ := exists_res (A := P.carrier) (a := a) (m := d ≫ e ≫ m) (by
      rw [ha.stage]
      have := 𝒩.le_precomp h.le (d ≫ e)
      simpa only [Category.assoc] using this)
    refine ⟨a', ?_, hba.res (hr.comp d) (f.arrow.natural ha')⟩
    have k := h.sub (d ≫ e) a a' (by simpa only [Category.assoc] using ha)
      (by simpa only [Category.assoc] using ha')
    simpa only [Category.assoc] using k
  · rw [← Category.assoc, inIdeal_map] at hb
    refine hb.bind fun U d ⟨a', ha', hba⟩ => ?_
    refine (h.dense (d ≫ e) a' (by simpa only [Category.assoc] using ha')).map
      fun V t ⟨a, a₁, ha, hr, haa⟩ => ?_
    refine ⟨a ≫ f.arrow.arrow, a₁ ≫ f.arrow.arrow, ?_, ?_, ?_⟩
    · have k := (inIdeal_map f ((t ≫ d ≫ e) ≫ I) (a ≫ f.arrow.arrow)).mpr
        (Locally.here ⟨a, by simpa only [Category.id_comp, Category.assoc] using ha, by
          rw [Category.id_comp]; exact below_refl Q _⟩)
      simpa only [Category.assoc] using k
    · have k := f.arrow.natural hr
      simpa only [Category.assoc] using k
    · have k := below_trans (hba.comp t) (by
        rw [← Category.assoc]
        exact below_map f haa)
      simpa only [Category.assoc] using k

/-- **The principal ideals commute with restriction.** -/
theorem idealRes_unit {a a' : T ⟶ P.carrier.total} (h : P.carrier.Res a m a') :
    IdealRes (a ≫ unitTotal σ P) m (a' ≫ unitTotal σ P) := by
  have hs : ∀ a : T ⟶ P.carrier.total,
      (a ≫ unitTotal σ P) ≫ idealStage σ P = a ≫ P.carrier.stage := fun a => by
    rw [← Category.assoc, unitTotal_over, Category.assoc, lift_fst]
  have hb : ∀ a : T ⟶ P.carrier.total,
      (a ≫ unitTotal σ P) ≫ idealBase σ P = a ≫ P.carrier.base := fun a => by
    rw [← Category.assoc, unitTotal_over, Category.assoc, lift_snd]
  refine ⟨by rw [hs]; exact h.le, by rw [hs, h.stage], by rw [hb, hb, h.base],
    fun S e b b' hb hr => ?_, fun S e b hb => ?_⟩
  · rw [← Category.assoc, inIdeal_unit] at hb ⊢
    exact hb.res hr (h.comp e)
  · rw [← Category.assoc, inIdeal_unit] at hb
    refine Locally.here ⟨e ≫ a, e ≫ a', ?_, ?_, ?_⟩
    · rw [Category.id_comp, ← Category.assoc, inIdeal_unit]
      exact below_refl P _
    · rw [Category.id_comp]
      exact h.comp e
    · rwa [Category.id_comp]

/-- **Unions of ideals commute with restriction.** Here the restrictions of `Q` are those of
ideals. -/
theorem idealRes_multOf (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P))
    (hθ : ∀ ⦃T : C⦄ (I : T ⟶ Q.carrier.total) (m : T ⟶ 𝒩.N) (I' : T ⟶ Q.carrier.total),
      Q.carrier.Res I m I' ↔ IdealRes (idealOf θ I) m (idealOf θ I'))
    {K K' : T ⟶ (idealFamily σ Q).left} (h : IdealRes K m K') :
    IdealRes (K ≫ multOf σ θ) m (K' ≫ multOf σ θ) := by
  have hs : ∀ J : T ⟶ (idealFamily σ Q).left,
      (J ≫ multOf σ θ) ≫ idealStage σ P = J ≫ idealStage σ Q := fun J => by
    rw [← Category.assoc, multOf_over, Category.assoc]
  have hb : ∀ J : T ⟶ (idealFamily σ Q).left,
      (J ≫ multOf σ θ) ≫ idealBase σ P = J ≫ idealBase σ Q := fun J => by
    rw [← Category.assoc, multOf_over, Category.assoc]
  refine ⟨by rw [hs]; exact h.le, by rw [hs, h.stage], by rw [hb, hb, h.base],
    fun S e a a' ha hr => ?_, fun S e b hb => ?_⟩
  · rw [← Category.assoc, inIdeal_multOf] at ha ⊢
    refine ha.map fun U d ⟨I, hI, haI⟩ => ?_
    obtain ⟨I₁, hI₁⟩ := exists_idealRes (idealOf θ I) (d ≫ e ≫ m) (by
      have hIs : idealOf θ I ≫ idealStage σ P = (d ≫ e ≫ K) ≫ idealStage σ Q := by
        rw [← hI.stage, ← Category.assoc, idealOf_over, Category.assoc, lift_fst]
      rw [hIs]
      have := 𝒩.le_precomp h.le (d ≫ e)
      simpa only [Category.assoc] using this)
    obtain ⟨I', rfl⟩ := exists_idealOf θ I₁
    refine ⟨I', ?_, ?_⟩
    · have k := h.sub (d ≫ e) I I' (by simpa only [Category.assoc] using hI)
        ((hθ _ _ _).mpr (by simpa only [Category.assoc] using hI₁))
      simpa only [Category.assoc] using k
    · have k := hI₁.sub (𝟙 U) (d ≫ a) (d ≫ a') (by rwa [Category.id_comp]) (by
        rw [Category.id_comp]
        exact hr.comp d)
      rwa [Category.id_comp] at k
  · rw [← Category.assoc, inIdeal_multOf] at hb
    refine hb.bind fun U d ⟨I', hI', hbI⟩ => ?_
    refine (h.dense (d ≫ e) I' (by simpa only [Category.assoc] using hI')).bind
      fun V t ⟨I, I₁, hI, hr, hII⟩ => ?_
    have hr' := (hθ I _ I₁).mp hr
    have hbI₁ : InIdeal ((t ≫ d) ≫ b) (idealOf θ I₁) := by
      refine idealOf_mono θ hII ?_
      have k := hbI.comp t
      simpa only [Category.assoc] using k
    have k := hr'.dense (𝟙 V) ((t ≫ d) ≫ b) (by rwa [Category.id_comp])
    refine k.map fun V' t' ⟨a, a₁, ha, hra, hba⟩ => ⟨a, a₁, ?_, ?_, ?_⟩
    · have k := (inIdeal_multOf θ ((t' ≫ t ≫ d ≫ e) ≫ K) a).mpr
        (Locally.here ⟨t' ≫ I, ?_, ?_⟩)
      · simpa only [Category.assoc] using k
      · have k' := hI.comp t'
        simpa only [Category.id_comp, Category.assoc] using k'
      · rw [Category.id_comp] at ha ⊢
        change InIdeal a ((t' ≫ I) ≫ θ.hom.arrow.left)
        rw [Category.assoc]
        exact ha
    · simpa only [Category.id_comp, Category.assoc] using hra
    · simpa only [Category.assoc] using hba

theorem stagedIdeals_res {T : C} (I : T ⟶ (stagedIdeals σ P).carrier.total) (m : T ⟶ 𝒩.N)
    (I' : T ⟶ (stagedIdeals σ P).carrier.total) : (stagedIdeals σ P).carrier.Res I m I' ↔
      IdealRes (idealOf (stagedIdealsIso σ P) I) m (idealOf (stagedIdealsIso σ P) I') := by
  have e : ∀ I : T ⟶ (stagedIdeals σ P).carrier.total, idealOf (stagedIdealsIso σ P) I = I :=
    fun I => Category.comp_id I
  rw [e, e]
  exact idealDiagram_res I m I'

/-- `a ∈ ⋃K` when `a ∈ I` for some `I ∈ K`. -/
theorem inIdeal_mult (K : T ⟶ (idealFamily σ (stagedIdeals σ P)).left)
    (a : T ⟶ P.carrier.total) : InIdeal a (K ≫ multTotal σ P) ↔
      Locally T (fun S e => ∃ I : S ⟶ (stagedIdeals σ P).carrier.total,
        InIdeal (σ := σ) I (e ≫ K) ∧ InIdeal (σ := σ) (P := P) (e ≫ a) I) := by
  have e : ∀ {S : C} (I : S ⟶ (stagedIdeals σ P).carrier.total),
      idealOf (stagedIdealsIso σ P) I = I := fun I => Category.comp_id I
  refine (inIdeal_multOf (stagedIdealsIso σ P) K a).trans ?_
  simp only [e]

end Restriction

/-! ## The monad -/

variable (σ)

/-- The restrictions of `Q` are those of ideals of `P`. -/
def IsIdealDiagram (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P)) : Prop :=
  ∀ ⦃T : C⦄ (I : T ⟶ Q.carrier.total) (m : T ⟶ 𝒩.N) (I' : T ⟶ Q.carrier.total),
    Q.carrier.Res I m I' ↔ IdealRes (idealOf θ I) m (idealOf θ I')

/-- A map of ideals which commutes with restriction is a morphism of diagrams. -/
theorem exists_idealMap {P₁ P₂ Q₁ Q₂ : OmegaCat (truthRepresentation X 𝒩 ρ)}
    (θ₁ : fibres Q₁ ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₁)) (h₁ : IsIdealDiagram σ θ₁)
    (θ₂ : fibres Q₂ ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₂)) (h₂ : IsIdealDiagram σ θ₂)
    (g : (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₁) ⟶ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₂))
    (hg : ∀ ⦃T : C⦄ {I I' : T ⟶ (idealFamily σ P₁).left} {m : T ⟶ 𝒩.N}, IdealRes I m I' →
      IdealRes (P := P₂) (I ≫ g.arrow.left) m (I' ≫ g.arrow.left)) :
    ∃ k : Q₁ ⟶ Q₂, fibresMap k = θ₁.hom ≫ g ≫ θ₂.inv := by
  have e : ∀ ⦃T : C⦄ (I : T ⟶ Q₁.carrier.total),
      idealOf θ₂ (I ≫ (θ₁.hom ≫ g ≫ θ₂.inv).arrow.left) = idealOf θ₁ I ≫ g.arrow.left := by
    intro T I
    have k : (θ₁.hom ≫ g ≫ θ₂.inv).arrow ≫ θ₂.hom.arrow = θ₁.hom.arrow ≫ g.arrow := by
      rw [← OmegaFunctor.arrow_comp, ← OmegaFunctor.arrow_comp, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (I ≫ ·) (congrArg CommaMorphism.left k)).trans
      (Category.assoc _ _ _).symm)
  refine exists_fibresMap _ fun T I I' m h => (h₂ _ _ _).mpr ?_
  rw [e, e]
  exact hg ((h₁ _ _ _).mp h)

/-- The values of the morphism of diagrams given by a map of ideals. -/
theorem idealMap_apply {P₁ P₂ Q₁ Q₂ : OmegaCat (truthRepresentation X 𝒩 ρ)}
    (θ₁ : fibres Q₁ ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₁))
    (θ₂ : fibres Q₂ ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₂))
    (g : (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₁) ⟶ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₂))
    {k : Q₁ ⟶ Q₂} (hk : fibresMap k = θ₁.hom ≫ g ≫ θ₂.inv) :
    k.arrow.arrow ≫ θ₂.hom.arrow.left = θ₁.hom.arrow.left ≫ g.arrow.left := by
  have h : fibresMap k ≫ θ₂.hom = θ₁.hom ≫ g := by
    rw [hk, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : fibres Q₁ ⟶ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P₂) => f.arrow.left) h

theorem principalMap_apply (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P)) {k : P ⟶ Q}
    (hk : fibresMap k = (JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P) ≫ θ.inv) :
    k.arrow.arrow ≫ θ.hom.arrow.left = unitTotal σ P := by
  have h : fibresMap k ≫ θ.hom = (JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P) := by
    rw [hk, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : fibres P ⟶ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P) => f.arrow.left) h

/-- The principal ideals are a morphism of diagrams. -/
theorem exists_principalMap (θ : fibres Q ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P))
    (h : IsIdealDiagram σ θ) :
    ∃ k : P ⟶ Q, fibresMap k = (JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P) ≫ θ.inv := by
  have e : ∀ ⦃T : C⦄ (a : T ⟶ P.carrier.total),
      idealOf θ (a ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P) ≫ θ.inv).arrow.left) =
        a ≫ unitTotal σ P := by
    intro T a
    have k : ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P) ≫ θ.inv).arrow ≫ θ.hom.arrow =
        ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P)).arrow := by
      rw [← OmegaFunctor.arrow_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (congrArg CommaMorphism.left k))
  refine exists_fibresMap _ fun T I I' m hr => (h _ _ _).mpr ?_
  rw [e, e]
  exact idealRes_unit hr

variable (P) in
theorem isIdealDiagram_staged : IsIdealDiagram σ (stagedIdealsIso σ P) :=
  fun _ => stagedIdeals_res

theorem exists_stagedMap (f : P ⟶ Q) : ∃ g : stagedIdeals σ P ⟶ stagedIdeals σ Q,
    fibresMap g = (stagedIdealsIso σ P).hom ≫ (JSigma ρ σ _).map (fibresMap f) ≫
      (stagedIdealsIso σ Q).inv :=
  exists_idealMap σ _ (isIdealDiagram_staged σ P) _ (isIdealDiagram_staged σ Q) _
    fun _ _ _ _ h => idealRes_map f h

variable (P) in
theorem exists_stagedUnit : ∃ g : P ⟶ stagedIdeals σ P,
    fibresMap g = (JSigma ρ σ _).unit (fibres P) ≫ (stagedIdealsIso σ P).inv :=
  exists_principalMap σ _ (isIdealDiagram_staged σ P)

variable (P) in
theorem exists_stagedMult : ∃ g : stagedIdeals σ (stagedIdeals σ P) ⟶ stagedIdeals σ P,
    fibresMap g = (stagedIdealsIso σ (stagedIdeals σ P)).hom ≫
      ((JSigma ρ σ _).map (stagedIdealsIso σ P).hom ≫ (JSigma ρ σ _).mult (fibres P)) ≫
        (stagedIdealsIso σ P).inv :=
  exists_idealMap σ _ (isIdealDiagram_staged σ (stagedIdeals σ P)) _ (isIdealDiagram_staged σ P)
    ((JSigma ρ σ _).map (stagedIdealsIso σ P).hom ≫ (JSigma ρ σ _).mult (fibres P))
    fun _ _ _ _ h => idealRes_multOf (stagedIdealsIso σ P) (isIdealDiagram_staged σ P) h

variable (ρ X 𝒩) in
/-- The operations of `J^st`, as a lift of the operations of `J` over `N × X`. -/
def stagedLift : MonadLift (fibresFunctor ρ X 𝒩) (JSigma ρ σ (𝒩.N ⊗ X)).monad where
  obj := stagedIdeals σ
  iso := stagedIdealsIso σ
  map f := (exists_stagedMap σ f).choose
  unit P := (exists_stagedUnit σ P).choose
  mult P := (exists_stagedMult σ P).choose
  map_spec f := (exists_stagedMap σ f).choose_spec
  unit_spec P := (exists_stagedUnit σ P).choose_spec
  mult_spec P := (exists_stagedMult σ P).choose_spec.trans
    (congrArg ((stagedIdealsIso σ (stagedIdeals σ P)).hom ≫ ·) (Category.assoc _ _ _))

variable (ρ X 𝒩) in
/-- **The monad `J^st`** on diagrams of internal posets (Lemma 34.20), formed stagewise from `J`. -/
def stagedMonad : Monad (OmegaCat (truthRepresentation X 𝒩 ρ)) := (stagedLift ρ X 𝒩 σ).monad

variable (P) in
@[simp] theorem stagedMonad_obj : (stagedMonad ρ X 𝒩 σ).obj P = stagedIdeals σ P := rfl

/-- `J^st(f)` is the lower image at every stage. -/
theorem stagedMonad_map (f : P ⟶ Q) :
    ((stagedMonad ρ X 𝒩 σ).map f).arrow.arrow = mapTotal σ f := by
  have h := idealMap_apply σ (stagedIdealsIso σ P) (stagedIdealsIso σ Q) _
    (exists_stagedMap σ f).choose_spec
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

variable (P) in
/-- The unit of `J^st` is the principal ideal at every stage. -/
theorem stagedMonad_unit : ((stagedMonad ρ X 𝒩 σ).η.app P).arrow.arrow = unitTotal σ P := by
  have h := principalMap_apply σ (stagedIdealsIso σ P) (exists_stagedUnit σ P).choose_spec
  exact (Category.comp_id _).symm.trans h

variable (P) in
/-- The multiplication of `J^st` is the union at every stage. -/
theorem stagedMonad_mult : ((stagedMonad ρ X 𝒩 σ).μ.app P).arrow.arrow = multTotal σ P := by
  have h := idealMap_apply σ (stagedIdealsIso σ (stagedIdeals σ P)) (stagedIdealsIso σ P) _
    (exists_stagedMult σ P).choose_spec
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end InverseDiagram

end EffectiveDomainTheory
